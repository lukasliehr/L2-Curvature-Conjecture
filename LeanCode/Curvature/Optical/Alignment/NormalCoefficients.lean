import Curvature.Optical.Alignment.Multipliers
import Curvature.Optical.Alignment.NormalField
import Curvature.Optical.Alignment.SlabEnergy
import Curvature.Optical.CutTrace.Positive.Energy

/-!
# The coefficients of the normal derivative and of the lapse

Lemma `st:fd115-3:normal-coefficients` for `S > 0`. The cutoff components `a = (ϑ_mW)_e` and `na`
are smooth with a fixed compact support. The derivatives of a along the sections are bounded on
every slice, its time derivative in the parallel frame is `ϑ_mΠ𝐃_{nL}W`, and
`d_Pn = n(κ - κ̄)` is bounded by the energies of the two covectors.
-/

open Filter MeasureTheory Module Set
open scoped ContDiff ENNReal Topology
noncomputable section
set_option synthInstance.maxSize 3072
set_option maxSynthPendingDepth 3

namespace Curvature.Optical.Alignment

open Angular (Space Sphere planeAt)
open AngularCutoff.Translated (graphConstant)
open Dispersive.Rays (TransportedDatum)
open Optical.AngularGeometry
open Optical.AngularGeometry.NormalSlab
open Optical.NormalData (Event Sign)
open Sharp (slab)
open Sharp.Euclidean (energy)
open Sharp.Frame (ListSpace Regular SlabField Word spatialGradient)
open Slab (side)
open Sobolev (axis classicalGradient)
open Strategy.Provisional

local notation "R₂" => EuclideanSpace ℝ (Fin 2)

variable {K Λ S η : ℝ}

set_option quotPrecheck false in
local notation "𝓧" => Icc (0:ℝ) S ×ˢ (univ : Set R₂)
local notation "𝓨" => side (Icc (0:ℝ) S) Space

theorem two_le_energy (A : Planar.Geometry K S) {a b : ℕ} (F : SlabField a b) :
    A.two F ≤ A.energy F := by
  by_cases h : Nonempty (A.Bulk F)
  · obtain ⟨u⟩ := h
    rw [A.energy_of_bulk u]
    exact le_self_add.trans (CutTrace.size_terms u).2.1
  · rw [A.energy_outside h]
    exact le_top

/-! ### The lapse along the sections -/

namespace FaceSetting
variable {T : TransportedDatum S} {σ : Sign} {θ : Sphere} {C : FaceChart T σ θ} {c : ℝ}
  (Q : FaceSetting C c K) {z : ℝ × R₂}

/-- The identity `d_Pn = n(κ - κ̄)` on the vectors of a section. -/
theorem lapse_deriv (C : FaceChart T σ θ) (c : ℝ) (hz : z ∈ 𝓧) (w : R₂) :
    fderiv ℝ (fun y => T.slab.n (C.face c (z.1,y))) z.2 w = T.slab.n (C.face c z) *
      ((kappaField T σ θ (C.face c z) fun _ => lift C c z w) -
        kappaBarField T σ θ (C.face c z) fun _ => lift C c z w) := by
  have hp : (C.face c z).1 ∈ Icc 0 S := hz.1
  have hA := face_along C c hz
  have hn : DifferentiableWithinAt ℝ T.slab.n 𝓨 (C.face c z) :=
    (T.slab.lapse_smoothWithin hp).differentiableWithinAt (by simp)
  have hm : MapsTo (C.face c) 𝓧 𝓨 := fun y hy => ⟨hy.1,mem_univ _⟩
  have h₁ := (MassiveShear.Face.fderiv_section (S := S) hz.1 (y := z.2)
    (hn.comp z hA.df hm) w).2
  have h₂ : fderivWithin ℝ (T.slab.n ∘ C.face c) 𝓧 z (0,w) =
      fderivWithin ℝ T.slab.n 𝓨 (C.face c z) (lift C c z w) := by
    rw [fderivWithin_comp z hn hA.df hm (hA.src z hz),ContinuousLinearMap.comp_apply,
      face_tangent_space C c hz]
  have h₀ : T.slab.n (C.face c z) ≠ 0 := (T.slab.positive _ hp _).ne'
  have h₃ : ((T.phase σ).jet (C.face c z) θ).dn (lift C c z w) =
      (T.slab.n (C.face c z))⁻¹ * fderivWithin ℝ T.slab.n 𝓨 (C.face c z) (lift C c z w) := by
    have h := (hn.hasFDerivWithinAt.log h₀).fderivWithin
      (Slab.unique ordConnected_Icc (slab_nontrivial T) (C.face c z) ⟨hp,mem_univ _⟩)
    exact DFunLike.congr_fun h _
  have h₄ : (kappaField T σ θ (C.face c z) fun _ => lift C c z w) -
      (kappaBarField T σ θ (C.face c z) fun _ => lift C c z w) =
        ((T.phase σ).jet (C.face c z) θ).dn (lift C c z w) := by
    change ((T.phase σ).jet (C.face c z) θ).kappa _ - (((T.phase σ).jet (C.face c z) θ).kappa _ -
      ((T.phase σ).jet (C.face c z) θ).dn ((T.phase σ).proj (C.face c z) θ (lift C c z w))) = _
    rw [lift_proj C c hz.1]
    ring
  rw [h₄,h₃,← mul_assoc,mul_inv_cancel₀ h₀,one_mul]
  exact h₁.symm.trans h₂

/-- A covector on a section vector, for the frame length of the covector. -/
theorem form_le (F : SlotField 1) (hz : z.1 ∈ Icc 0 S) (w : R₂) :
    |F (C.face c z) fun _ => lift C c z w| ≤
      √((Q.A.P z.1).g z.2 w w) * Q.A.magnitude (C.planeField c F) z := by
  let e := Q.A.e z.1 z.2
  let f : Event →L[ℝ] ℝ := (F (C.face c z)).toContinuousLinearMap (fun _ => 0) 0
  have hf (X : Event) : f X = F (C.face c z) fun _ => X :=
    congrArg (F (C.face c z)) (funext fun i => by rw [Subsingleton.elim i 0,Function.update_self])
  have h₁ : f (lift C c z w) = ∑ a, e.repr w a * f (Q.screen z a) := by
    conv_lhs => rw [← e.sum_repr w]
    simp only [map_sum,map_smul,smul_eq_mul]
    rfl
  have h₂ : ∑ a, |e.repr w a| ^ 2 = (Q.A.P z.1).g z.2 w w := by
    conv_rhs => rw [← e.sum_repr w]
    simp only [map_sum,_root_.sum_apply,map_smul,_root_.smul_apply,smul_eq_mul,e,
      Q.A.ortho z.1 hz z.2]
    simp only [Fin.sum_univ_two,sq_abs]
    norm_num
    ring
  have h₃ : Q.A.magnitude (C.planeField c F) z = √(∑ a, |f (Q.screen z a)| ^ 2) := by
    rw [Q.magnitude_frame,frameLength_eq]
    refine congrArg Real.sqrt ?_
    rw [← (Equiv.funUnique (Fin 1) (Fin 2)).symm.sum_comp]
    exact Finset.sum_congr rfl fun a _ => by rw [sq_abs,hf]; rfl
  rw [← hf,h₁,h₃,← h₂]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simp only [abs_mul]
  exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _

/-- The gradient of the lapse in the labels, `|∂_yn| ≤ √(2K)(|κ| + |κ̄|)`. -/
theorem lapse_gradient_le (hz : z ∈ 𝓧) (hn : |T.slab.n (C.face c z)| ≤ 1) :
    ‖slabGradient (fun z => T.slab.n (C.face c z)) z‖ ≤ √(2*K) *
      (Q.A.magnitude (C.planeField c (kappaField T σ θ)) z +
        Q.A.magnitude (C.planeField c (kappaBarField T σ θ)) z) := by
  have hK : 0 ≤ K := (Q.A.P z.1).pos.le
  let a := Q.A.magnitude (C.planeField c (kappaField T σ θ)) z
  let b := Q.A.magnitude (C.planeField c (kappaBarField T σ θ)) z
  have hs : 0 ≤ a + b := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hi (i : Fin 2) : ‖slabGradient (fun z => T.slab.n (C.face c z)) z i‖ ≤ √K * (a + b) := by
    change ‖fderiv ℝ (fun y => T.slab.n (C.face c (z.1,y))) z.2 (axis i)‖ ≤ _
    have hg : √((Q.A.P z.1).g z.2 (axis i) (axis i)) ≤ √K := Real.sqrt_le_sqrt (by
      simpa only [Sobolev.norm_axis,one_pow,mul_one] using ((Q.A.P z.1).bounds z.2 (axis i)).2)
    have h₁ := (Q.form_le (kappaField T σ θ) hz.1 (axis i)).trans
      (mul_le_mul_of_nonneg_right hg (norm_nonneg _))
    have h₂ := (Q.form_le (kappaBarField T σ θ) hz.1 (axis i)).trans
      (mul_le_mul_of_nonneg_right hg (norm_nonneg _))
    rw [lapse_deriv C c hz,norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
    refine (mul_le_of_le_one_left (abs_nonneg _) hn).trans ((abs_sub _ _).trans ?_)
    rw [mul_add]
    exact add_le_add h₁ h₂
  refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) hs)
  rw [Sobolev.gradient_norm_sq,Fin.sum_univ_two,mul_pow,Real.sq_sqrt (by positivity)]
  have h₀ := pow_le_pow_left₀ (norm_nonneg _) (hi 0) 2
  have h₁ := pow_le_pow_left₀ (norm_nonneg _) (hi 1) 2
  rw [mul_pow,Real.sq_sqrt hK] at h₀ h₁
  linarith

end FaceSetting

/-! ### The slices -/

namespace SlabData
variable {p : Heat.Profiles} (D : SlabData p K Λ S η) (σ : Sign) (θ : Sphere) (c : ℝ) {t : ℝ}
  {v : planeAt θ}

/-- The covector `W♭` on the face in the labels of the sections. -/
def faceW (v : planeAt θ) : SlabField 0 1 :=
  (D.chart σ θ).planeField c (D.toBackground.flatW σ θ v)

theorem faceW_le (hv : ‖v‖ = 1) (ht : t ∈ Icc 0 S) (y : R₂) :
    (D.planar σ θ c).A.magnitude (D.faceW σ θ c v) (t,y) ≤ K :=
  (D.toBackground.W_magnitude σ θ v (D.planar σ θ c) (z := (t,y)) ht).trans_le
    (D.bounded σ θ v hv _ ⟨ht,mem_univ _⟩)

theorem lengthW_slice (hv : ‖v‖ = 1) (ht : t ∈ Icc 0 S) {f : R₂ → ℝ}
    (hf : ∀ y, |f y| ≤ |D.toBackground.lengthW σ θ v (t,D.X σ θ c t y)|) :
    eLpNorm f 2 volume ≤ ENNReal.ofReal (K*η) :=
  (D.slice_le_max σ θ c hf ht).trans
    ((le_self_add.trans le_self_add).trans (D.angular σ θ c v hv))

/-- **Lemma** `st:fd115-3:normal-coefficients` on the slices of a slab. The section derivative of W
is bounded in `L²(dy)` at every time, and W is bounded. -/
theorem normal_slice (hv : ‖v‖ = 1) (ht : t ∈ Icc 0 S) :
    eLpNorm (fun y => (D.planar σ θ c).A.magnitude (fun z =>
      spatialGradient ((D.planar σ θ c).A.P z.1) (fun y => D.faceW σ θ c v (z.1,y)) z.2) (t,y))
        2 volume ≤ ENNReal.ofReal (K*η) ∧
    ∀ y, (D.planar σ θ c).A.magnitude (D.faceW σ θ c v) (t,y) ≤ K :=
  ⟨D.lengthW_slice σ θ c hv ht fun y => abs_le_abs_of_nonneg (norm_nonneg _)
    (D.toBackground.gradientW_magnitude σ θ v (D.planar σ θ c) (z := (t,y)) ht),
      D.faceW_le σ θ c hv ht⟩

end SlabData
end Curvature.Optical.Alignment
