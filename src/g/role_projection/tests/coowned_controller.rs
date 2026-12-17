//! Couple source-head authority to actual sealed bytes, not a supplied owner table.
use super::*;
use crate::test_support::{lean_choreo::LeanChoreo, lean_descriptor::descriptor_source};
use std::{format, fs, string::String, vec::Vec};

type FirstFile<'r> = g::Msg<1, Endpoint<'r, 9>>;
type SecondFile<'r> = g::Msg<2, Endpoint<'r, 10>>;
type First = g::Msg<3, u32>;
type Second = g::Msg<4, u32>;
type NoticeFirst = g::Msg<5, ()>;
type NoticeSecond = g::Msg<6, ()>;
type FirstAck = g::Msg<7, ()>;
type SecondAck = g::Msg<8, ()>;
type Left = g::Seq<
    g::Seq<g::Send<9, 0, First>, g::Send<0, 2, FirstAck>>,
    g::Seq<g::Send<2, 1, NoticeFirst>, g::Send<1, 2, SecondAck>>,
>;
type Right = g::Seq<
    g::Seq<g::Send<10, 1, Second>, g::Send<1, 2, SecondAck>>,
    g::Seq<g::Send<2, 0, NoticeSecond>, g::Send<0, 2, FirstAck>>,
>;
type Steps<'r> = g::Seq<
    g::Par<g::Send<0, 2, FirstFile<'r>>, g::Send<1, 2, SecondFile<'r>>>,
    g::Seq<
        g::Roll<g::Resolve<g::Route<Left, Right>, 8202>>,
        g::Par<g::Send<2, 0, FirstFile<'r>>, g::Send<2, 1, SecondFile<'r>>>,
    >,
>;

#[test]
fn coowned_controller_heads_export_actual_source_and_image() {
    let () = g::ProgramProjection::<Steps, 32>::VALIDATION;
    let image = RoleProjection::<2, Steps, 32>::IMAGE_REF;
    let program = image.program();
    let mut heads = Vec::new();
    let mut scopes = Vec::new();
    let mut exclusions = Vec::new();
    for row in 0..program.columns.route_resolver_count() {
        let (scope, resolver) = program.route_resolver_authority_at_row(row).unwrap();
        let resolver = resolver.unwrap().resolver_id();
        scopes.push(format!("({}, {resolver})", scope.raw()));
        assert!(program.source_route_controller_head(scope, 9).is_some());
        assert!(program.source_route_controller_head(scope, 10).is_some());
        // The holder is a sequential suffix sender, not a first source head.
        assert!(program.source_route_controller_head(scope, 2).is_none());
        for view in 0..=10 {
            let found = match program.source_route_controller_head(scope, view) {
                Some(event) => format!("some {event}"),
                None => String::from("none"),
            };
            heads.push(format!("({}, {view}, {found})", scope.raw()));
        }
        let (start, split, stop) = program.source_route_bounds(scope).unwrap();
        for (arm, range) in [(0, start..split), (1, split..stop)] {
            for view in 0..=10 {
                let absent = range.clone().all(|event| {
                    let atom = program.event_atom_at(event);
                    atom.from != view
                        && atom.to != view
                        && atom.payload != crate::eff::EventPayload::Endpoint(view)
                });
                exclusions.push(format!("({}, {arm}, {view}, {absent})", scope.raw()));
            }
        }
    }
    let source = format!(
        "import Hibana.CoownedResolverWait\n\n\
         set_option maxRecDepth 10000\n\n\
         def nativeCoownedChoreo : Hibana.Choreo := {}\n\n\
         def nativeCoownedImage : Hibana.RustDescriptorImage := {}\n\n\
         def nativeCoownedHeads : List (Nat × Nat × Option Nat) := [{}]\n\n\
         def nativeCoownedScopes : List (Nat × Nat) := [{}]\n\n\
         def nativeCoownedExclusions : List (Nat × Nat × Nat × Bool) := [{}]\n\n\
         theorem nativeCoownedControllerImageMatchesSource :\n  \
         nativeCoownedImage.actorControllerCheck nativeCoownedChoreo = true := by decide\n\n\
         theorem nativeCoownedHeadQueriesMatchSource :\n  \
         nativeCoownedHeads.all (fun (scope, view, observed) =>\n    \
           ((Hibana.CoownedController.sourceRouteSite? nativeCoownedChoreo scope).bind\n      \
             (fun site => (site.heads.find? (fun head =>\n        \
               head.endpoint.component == 0 && head.endpoint.role == view)).map (·.event)))\n      \
               == observed) = true := by decide\n\n\
         theorem nativeCoownedScopeCertificatesMatchRealBytes :\n  \
         nativeCoownedScopes.all (fun (scope, resolver) =>\n    \
           (Hibana.CoownedController.scopeCertificate? nativeCoownedChoreo nativeCoownedImage\n      \
             scope resolver).any (fun (source, columns, site) =>\n        \
               Hibana.CoownedController.sourceHeadReference? source columns site == some 2))\n    \
             = true := by decide\n\n\
         theorem nativeCoownedSelectedArmExclusionMatchesSource :\n  \
         nativeCoownedExclusions.all (fun (scope, arm, view, observed) =>\n    \
           (Hibana.CoownedController.sourceRouteSite? nativeCoownedChoreo scope).any (fun site =>\n      \
             match Hibana.InactiveResolverArm.decodeArm arm with\n      \
             | none => false\n      \
             | some selected =>\n        \
               Hibana.CoownedResolverWait.armExcludes site selected view == observed)) = true := by decide\n\n\
         #print axioms nativeCoownedControllerImageMatchesSource\n\
         #print axioms nativeCoownedHeadQueriesMatchSource\n\
         #print axioms nativeCoownedScopeCertificatesMatchRealBytes\n\
         #print axioms nativeCoownedSelectedArmExclusionMatchesSource\n",
        Steps::lean_source(),
        descriptor_source(RoleDescriptorRef::from_resident(image)),
        heads.join(", "),
        scopes.join(", "),
        exclusions.join(", "),
    );
    let target = std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("target/lean-proof/CoownedControllerGenerated.lean");
    fs::create_dir_all(target.parent().unwrap()).unwrap();
    fs::write(target, source).unwrap();
}
