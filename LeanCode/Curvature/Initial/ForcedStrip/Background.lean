import Curvature.Initial.ForcedStrip.Background.Integration
import Curvature.Initial.ForcedStrip.Background.Matrix

/-!
# Calculus for angular variations

Item (14) of `st:initial-angular:forced-strip:background`. A fixed
direction is an ambient coordinate vector. On an open domain,
the formulas apply to any extension agreeing there.
-/

open Filter Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Initial.ForcedStrip.Background

variable {E F G H : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {x : E} {f : E → F} {A : E →L[ℝ] F}

theorem chain {g : F → G} {B : F →L[ℝ] G} (hf : HasFDerivAt f A x)
    (hg : HasFDerivAt g B (f x)) :
    HasFDerivAt (g ∘ f) (B.comp A) x :=
  hg.comp x hf

theorem symmetry (hf : ContDiffAt ℝ 2 f x) (v w : E) :
    fderiv ℝ (fderiv ℝ f) x v w = fderiv ℝ (fderiv ℝ f) x w v ∧
    fderiv ℝ (fun y => fderiv ℝ f y w) x v = fderiv ℝ (fun y => fderiv ℝ f y v) x w := by
  obtain ⟨he,hs⟩ := GeometryBackground.mixed_second hf v w
  exact ⟨hs,(he.trans hs).trans (GeometryBackground.mixed_second hf w v).1.symm⟩

theorem extension {U : Set E} {g : E → F} (ho : IsOpen U) (hx : x ∈ U) (he : EqOn f g U) :
    fderiv ℝ f x = fderiv ℝ g x ∧ fderiv ℝ (fderiv ℝ f) x = fderiv ℝ (fderiv ℝ g) x := by
  have hd : EqOn (fderiv ℝ f) (fderiv ℝ g) U :=
    fun _ hy => (he.eventuallyEq_of_mem (ho.mem_nhds hy)).fderiv_eq
  exact ⟨hd hx,(hd.eventuallyEq_of_mem (ho.mem_nhds hx)).fderiv_eq⟩

theorem evaluation {c : E → F →L[ℝ] G} {B : E →L[ℝ] F →L[ℝ] G}
    (hc : HasFDerivAt c B x) (hf : HasFDerivAt f A x) :
    ∃ D : E →L[ℝ] G, HasFDerivAt (fun y => c y (f y)) D x ∧
      ∀ h, D h = B h (f x) + c x (A h) :=
  ⟨_,hc.clm_apply hf,fun _ => add_comm _ _⟩

theorem bilinear (Q : F →L[ℝ] G →L[ℝ] H) {g : E → G} {B : E →L[ℝ] G}
    (hf : HasFDerivAt f A x) (hg : HasFDerivAt g B x) :
    ∃ D : E →L[ℝ] H, HasFDerivAt (fun y => Q (f y) (g y)) D x ∧
      ∀ h, D h = Q (A h) (g x) + Q (f x) (B h) :=
  HarmonicBackground.bilinear Q hf hg

end Curvature.Initial.ForcedStrip.Background
