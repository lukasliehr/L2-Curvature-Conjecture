import Curvature.Extension.Classical.Agreement.Congruence
import Curvature.Weighted.MatrixInverse

/-!
# Weak constraints on smooth open patches

The metric, the second form, and each required Christoffel symbol are
identified separately on the patch. No derivatives across the boundary
of the patch are taken.
-/

open Filter MeasureTheory Set
open scoped ContDiff Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Extension.Classical

open Weighted

variable {Ω : Region}

theorem weakD_agrees {i : Spatial} {f g : X → ℝ} (hd : HasPartial i f)
    (he : f =ᵐ[vol Ω] g) (hs : ContDiffOn ℝ ∞ g Ω) :
    weakD i f =ᵐ[vol Ω] Radial.partial₁ i g := by
  have hw := Sobolev.HasWeakDeriv.restrict hd (le_top : Ω ≤ ⊤)
  rw [coordinateDirections_unit] at hw
  exact hw.eq_of_source (Sobolev.hasWeakDeriv_of_contDiffOn
    (hs.of_le (by simp)) (Radial.basisVector i)) he

def matrixCoord (i j : Spatial) : Matrix3 →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun A := A i j
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }

theorem coord_smooth {g : X → Matrix3} (hs : ContDiffOn ℝ ∞ g Ω) (i j : Spatial) :
    ContDiffOn ℝ ∞ (fun x => g x i j) Ω :=
  (matrixCoord i j).contDiff.comp_contDiffOn hs

theorem partial_smooth {f : X → ℝ} (hs : ContDiffOn ℝ ∞ f Ω) (i : Spatial) :
    ContDiffOn ℝ ∞ (Radial.partial₁ i f) Ω :=
  (hs.fderiv_of_isOpen Ω.isOpen (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)).clm_apply contDiffOn_const

theorem christoffel_smooth {g : X → Matrix3} (hs : ContDiffOn ℝ ∞ g Ω) (hp : Positive g Ω)
    (a i j : Spatial) : ContDiffOn ℝ ∞ (christoffel Radial.partial₁ g a i j) Ω := by
  have hinv := (Weighted.matrix_inverse Ω.isOpen (by simp) hs (fun x hx => (hp x hx).det_pos.ne')).1
  unfold christoffel
  refine contDiffOn_const.mul (ContDiffOn.sum fun l _ => ?_)
  exact (coord_smooth hinv a l).mul (((partial_smooth (coord_smooth hs j l) i).add
    (partial_smooth (coord_smooth hs i l) j)).sub (partial_smooth (coord_smooth hs i j) l))

theorem PhiRaw_agrees {z : Correction} {b : P} {g k : X → Matrix3} (hd : WeakConstraintData z b)
    (hg : metric z b =ᵐ[vol Ω] g) (hk : joinedK z b =ᵐ[vol Ω] k)
    (hgs : ContDiffOn ℝ ∞ g Ω) (hks : ContDiffOn ℝ ∞ k Ω) (hp : Positive g Ω) :
    PhiRaw z b =ᵐ[vol Ω] fun x => WithLp.toLp 2
      (scalarCurvature Radial.partial₁ g x - normKsq g k x, divergence Radial.partial₁ g k x) := by
  have hΓ : ∀ᵐ x ∂vol Ω, ∀ a i j, christoffel weakD (metric z b) a i j x =
      christoffel Radial.partial₁ g a i j x := by
    have hm (i j l : Spatial) := weakD_agrees (hd.metric_partial i j l)
      (hg.fun_comp (matrixCoord j l)) (coord_smooth hgs j l)
    filter_upwards [hg, ae_all_iff.mpr fun i => ae_all_iff.mpr fun j =>
      ae_all_iff.mpr (hm i j)] with x hx hx'
    exact christoffel_congr_at hx hx'
  have he (a i j : Spatial) : christoffel weakD (metric z b) a i j =ᵐ[vol Ω]
      christoffel Radial.partial₁ g a i j := hΓ.mono fun _ hx => hx a i j
  have h₁ (i j l : Spatial) := weakD_agrees (hd.connection_first i j l) (he i j l)
    (christoffel_smooth hgs hp i j l)
  have h₂ (i j l : Spatial) := weakD_agrees (hd.connection_second i j l) (he i i l)
    (christoffel_smooth hgs hp i i l)
  have h₃ (i j l : Spatial) := weakD_agrees (hd.second_partial i j l)
    (hk.fun_comp (matrixCoord j l)) (coord_smooth hks j l)
  filter_upwards [hg, hk, hΓ,
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ae_all_iff.mpr (h₁ i j),
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ae_all_iff.mpr (h₂ i j),
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ae_all_iff.mpr (h₃ i j)]
      with x hx hy hz ha hb hc
  exact PhiRaw_congr_at (d := Radial.partial₁) hx hy hz ha hb hc

end Curvature.Extension.Classical
