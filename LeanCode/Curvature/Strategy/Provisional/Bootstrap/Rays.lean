import Curvature.Optical.Estimates.RayRepresentatives
import Curvature.Strategy.Provisional.Bootstrap.Splittings

/-!
# The pointwise rays of the sharp theorem

For `st:fd152-4:bootstrap`. The four lengths of the first row are continuous on the closed cylinder
in graph labels. By `st:fm114-1:ray-representatives` the pointwise supremum of each ray norm is the
essential supremum of the sharp theorem, so the first row is at most `C_sη` on every face.
-/

open Filter Function MeasureTheory Module Set Manifold IsManifold
open scoped Curvature.Optical.Slab ContDiff ENNReal Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Strategy.Provisional.PrefixLabels.SharpInputs

open Angular (Space Sphere)
open Dispersive.Rays (TransportedDatum)
open Heat (Profiles)
open Optical
open Optical.Bootstrap (scalarField)
open Optical.NormalData (Event Sign)
open Sharp.Frame (SlabField)

local notation "R₂" => EuclideanSpace ℝ (Fin 2)

variable {S Λ D d : ℝ} {G : Geometry S d} {h : UniformDatum G.transported Λ}
  {o : G.transported.slab.Oriented} {L : PrefixLabels h o} {p : Profiles}
  {C C_o C_ℓ a m η r K : ℝ} (I : L.SharpInputs p D C C_o C_ℓ a m η r) (hK : 1 ≤ K)
  (F : Sharp.Cutoff) (hη : 0 < η)
  (hl : r + η ≤ Optical.Bootstrap.threshold (sharpCost Λ D K C C_o C_ℓ))
  (σ : Sign) (θ : Sphere) (c : ℝ)

/-- The pointwise ray supremum of a smooth length is the essential one on the selected face. -/
theorem ray_essential {k : ℕ} {U : SlabField 0 k} {f : SlotField k}
    (hU : Sharp.Frame.Smooth S U)
    (he : ∀ z ∈ ClosedData.cylinder 0 S R₂, U z = (L.graphChart σ θ).planeField c f z) :
    rayNorm G.transported σ θ c S f = Sharp.Q S ((I.face hK F hη hl σ θ c).setting.list U) := by
  let A := I.face hK F hη hl σ θ c
  let g : ℝ × R₂ → ℝ := fun z => ‖A.setting.list U z‖
  have hg : ContinuousOn g (Icc 0 S ×ˢ univ) :=
    (Massive.Commutator.list_smooth A.setting hU).continuousOn.norm
  have h₁ : rayNorm G.transported σ θ c S f =
      ⨆ y : R₂, eLpNorm (fun t => g (t,y)) 2 (volume.restrict (Icc 0 S)) := by
    rw [(L.graphChart σ θ).rayNorm_eq h c le_rfl f]
    refine iSup_congr fun y => eLpNorm_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have hz : ((t,y) : ℝ × R₂) ∈ ClosedData.cylinder 0 S R₂ := ⟨ht,mem_univ _⟩
    refine (L.length_setting I.comparison σ θ c f hz).symm.trans ?_
    refine Eq.trans ?_ (A.setting.list_length U hz)
    exact congrArg (Tensor.metricNorm ((L.setting I.comparison σ θ c).flat (t,y))) (he _ hz).symm
  have h₂ (y : R₂) : eLpNorm (fun t => A.setting.list U (t,y)) 2 (Sharp.time S) =
      ENNReal.ofReal (RayRepresentatives.rayL2 S g y) :=
    (eLpNorm_norm _).symm.trans (RayRepresentatives.rayL2_eLpNorm hg y).symm
  have h₃ : Sharp.Q S (A.setting.list U) =
      eLpNorm (fun y => ENNReal.ofReal (RayRepresentatives.rayL2 S g y)) ⊤ volume :=
    congrArg (fun f : R₂ → ℝ≥0∞ => eLpNorm f ⊤ volume) (funext h₂)
  refine h₁.trans ((RayRepresentatives.rayL2_sup G.length.le hg).trans (Eq.trans ?_ h₃.symm))
  refine eLpNorm_congr_enorm_ae (.of_forall fun y => ?_)
  rw [enorm_eq_self,Real.enorm_eq_ofReal_abs,
    abs_of_nonneg (show 0 ≤ RayRepresentatives.rayL2 S g y from Real.sqrt_nonneg _)]

/-- The first row of a face is at most the sum of the four rays and the two block norms. -/
theorem rayRow_le_six : rayRow G.transported σ θ c S ≤
    Optical.Bootstrap.Degenerate.six (I.face hK F hη hl σ θ c).toSelection
      (I.face hK F hη hl σ θ c).comparison := by
  let A := I.face hK F hη hl σ θ c
  have h₁ := I.ray_essential hK F hη hl σ θ c (f := chiField G.transported σ θ)
    (CutTrace.chi_smooth A.setting) fun z hz => L.chi_eq I.comparison σ θ c hz
  have h₂ := I.ray_essential hK F hη hl σ θ c (f := defectField G.transported σ θ)
    A.defect_smooth fun z hz => L.defect_eq I.comparison σ θ c hz
  have h₃ := I.ray_essential hK F hη hl σ θ c (f := kappaBarField G.transported σ θ)
    A.setting.kappaBar_smooth fun z hz => L.kappaBar_eq I.comparison σ θ c hz
  have h₄ := I.ray_essential hK F hη hl σ θ c (f := zetaField G.transported σ θ)
    A.setting.zeta_smooth fun z hz => L.zeta_eq I.comparison σ θ c hz
  rw [rayRow,h₁,h₂,h₃,h₄]
  refine le_trans (le_of_eq ?_) (le_self_add.trans le_self_add)
  ac_rfl

end Curvature.Strategy.Provisional.PrefixLabels.SharpInputs
