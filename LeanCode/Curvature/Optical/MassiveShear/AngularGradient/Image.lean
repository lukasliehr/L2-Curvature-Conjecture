import Curvature.Optical.MassiveShear.AngularGradient.Source

/-!
# Common bounds for the entries of the two sources

For `st:fd116-2:angular-gradient`. The constants depend on `K`, the thresholds and the profiles
only. The entries of the source of the angular derivative are continuous since the source is the
image of a smooth section under the shifted block.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.MassiveShear

open AngularGeometry AngularGeometry.NormalSlab AngularGeometry.PositivePhase
open AngularGradient (Entry fourCost fourCost_pos)
open Angular (Sphere Space planeAt)
open Heat.Parameter (Time)
open PhaseSlab (chiHat tau)
open Sharp (X)
open Sharp.Frame (Word)
open Transverse (Sized)

/-- The bound of the first source of the angular derivative. -/
def firstCost {K : ℝ} (T : Thresholds K) (prof : Heat.Profiles) : ℝ :=
  K + 3*K*Prepared.transverseCost T prof + 30*K^2*Prepared.splitCost T prof

/-- The bound of the square integrable part of the second source. -/
def tailCost {K : ℝ} (T : Thresholds K) (prof : Heat.Profiles) : ℝ :=
  1300*K^3 + 50*K^2*Prepared.splitCost T prof + 4*K*Prepared.transverseCost T prof

/-- The weight of the comparison function in the second source. -/
def secondWeight (K : ℝ) : ℝ :=
  5 + |(3/2 : ℝ)| * (velocityCost K * 1 + 2 * (velocityCost K * 1)) +
    |(1/2 : ℝ)| * (2 * (velocityCost K * 1))

/-- The bound of the second source at the order `-1/2`. -/
def secondCost {K : ℝ} (T : Thresholds K) (prof : Heat.Profiles) : ℝ :=
  10*fourCost*K^2 + tailCost T prof + |(3/2 : ℝ)| * (turnCost K * K + 2 * (turnCost K * K)) +
    |(1/2 : ℝ)| * (2 * (turnCost K * (2 * Face.incomingCost K)))

/-- The common bound of the entries of the source of the angular derivative. -/
def imageCost {K : ℝ} (T : Thresholds K) (prof : Heat.Profiles) : ℝ :=
  firstCost T prof + |√2| * secondCost T prof

/-- The common bound of the entries of the source of the residual. -/
def sourceCost (K : ℝ) : ℝ := 2*K + |√2| * (K + 200*K^2)

theorem stf_add_smul {S : ℝ} (G : Geometry S) (θ : Sphere) (p : ℝ × Space)
    (A B : (ℝ × Space) [×2]→L[ℝ] ℝ) (c : ℝ) : (G.phase.jet p θ).stf (A + c • B) =
      (G.phase.jet p θ).stf A + c • (G.phase.jet p θ).stf B := by
  simp only [Jet.stf,map_add,map_smul,add_apply,smul_apply,smul_eq_mul]
  module

theorem one_smul_entry (c : ℝ) (a : (ℝ × Space) →L[ℝ] ℝ) (Y : ℝ × Space) :
    (c • AngularGeometry.one a) ![Y] = c * a Y := rfl

/-- The sum of three continuous functions with a factor, given pointwise. -/
private theorem sum_continuous {a b c f : X → ℝ} {r : ℝ} (ha : Continuous a) (hb : Continuous b)
    (hc : Continuous c) (h : ∀ y, f y = a y + b y + r * c y) : Continuous f := by
  rw [funext h]
  exact (ha.add hb).add (continuous_const.mul hc)

namespace Prepared

variable {K : ℝ} {T : Thresholds K} {prof : Heat.Profiles} {S h η : ℝ}

/-- The first source is a symmetric trace-free screen tensor. -/
theorem residualFirst_fixed (D : Prepared K T prof S h η)
    (Z : ℝ × Space → Sphere → (ℝ × Space) [×1]→L[ℝ] ℝ) (t : Time S) {θ : Sphere} (ϑ : planeAt θ)
    {p : ℝ × Space} (hp : p.1 ∈ Icc 0 S) :
    AngularGeometry.pull (D.phase.proj p θ) (D.residualFirst Z t p θ (direction θ ϑ)) =
        D.residualFirst Z t p θ (direction θ ϑ) ∧
      (D.phase.jet p θ).stf (D.residualFirst Z t p θ (direction θ ϑ)) =
        D.residualFirst Z t p θ (direction θ ϑ) := by
  have hθ : θ ∈ (univ : Set Sphere) := mem_univ θ
  have h₁ := (D.dchi_tensor ϑ).screen p hp
  have h₂ := angularCommutator_screen (P := D.phase) (p := p) hp hθ (direction θ ϑ) (D.at Z t)
  have e : D.residualFirst Z t p θ (direction θ ϑ) =
      (D.phase.jet p θ).stf (two (D.phase.dchi p θ (direction θ ϑ))) +
        √2 • (D.phase.jet p θ).stf (angularCommutator D.phase (D.at Z t) p θ (direction θ ϑ)) := by
    rw [residualFirst,dang_chiHat (P := D.phase) (p := p) hp hθ (direction θ ϑ)]
  have e₁ := stf_screen (P := D.phase) (p := p) hp hθ h₁
  have e₂ := stf_screen (P := D.phase) (p := p) hp hθ h₂
  rw [e,stf_add_smul,stf_idem (P := D.phase) (p := p) hp hθ h₁,
    stf_idem (P := D.phase) (p := p) hp hθ h₂]
  refine ⟨ContinuousMultilinearMap.ext fun m => ?_,rfl⟩
  exact congrArg₂ (fun a b : ℝ => a + √2 * b) (DFunLike.congr_fun e₁ m) (DFunLike.congr_fun e₂ m)

variable {D : Prepared K T prof S h η} {U : ℝ × Space → Sphere → (ℝ × Space) [×2]→L[ℝ] ℝ}
    {Z : ℝ × Space → Sphere → (ℝ × Space) [×1]→L[ℝ] ℝ} (H : D.Split U Z) (v : ℝ) (θ : Sphere)
    (t : Time S)

include H in
/-- The entries of the source of the angular derivative are continuous on a cut. -/
theorem Split.image_continuous (ϑ : planeAt θ) :
    (∀ w : Word 2, Continuous fun y => D.residualFirst Z t ((D.sheet v θ t).Φ y) θ
      (direction θ ϑ) fun i => (D.sheet v θ t).E y (w i)) ∧
    ∀ i : Fin 2, Continuous fun y => D.residualSecond U t ((D.sheet v θ t).Φ y) θ
      (direction θ ϑ) ((D.sheet v θ t).E y i) := by
  have hc : Continuous (D.residualImage U Z v θ t (direction θ ϑ)) :=
    (shifted_smooth (D.cut v θ t) (H.residualAngular_domain v θ t (direction θ ϑ)).smooth).congr
      (H.residualAngular_equation v θ t (direction θ ϑ))
  have hf (y : X) := D.residualFirst_fixed Z t ϑ (p := (D.sheet v θ t).Φ y) (D.sheet v θ t).time
  obtain ⟨h₁,h₂⟩ := (D.sheet v θ t).rotatedPair_entries
    (U := fun y => D.residualFirst Z t ((D.sheet v θ t).Φ y) θ (direction θ ϑ))
    (V := fun y => √2 • AngularGeometry.one
      (D.residualSecond U t ((D.sheet v θ t).Φ y) θ (direction θ ϑ))) hc
    (fun y => (hf y).1) fun y => (hf y).2
  simp only [one_smul_entry] at h₂
  refine ⟨h₁,fun i => ?_⟩
  have h₃ : Continuous fun y => (√2)⁻¹ * (√2 * D.residualSecond U t ((D.sheet v θ t).Φ y) θ
      (direction θ ϑ) ((D.sheet v θ t).E y i)) := continuous_const.mul (h₂ i)
  simpa only [inv_mul_cancel_left₀ (Real.sqrt_ne_zero'.mpr two_pos)] using h₃

variable {ϑ : planeAt θ} (hϑ : ‖ϑ‖ = 1)
include H hϑ

/-- The first source is small in `L²` on every cut. -/
theorem Split.first_entry (w : Word 2) : Sized 2 (fun y => D.residualFirst Z t
    ((D.sheet v θ t).Φ y) θ (direction θ ϑ) fun i => (D.sheet v θ t).E y (w i))
      (firstCost T prof * η) := by
  have hK := D.K_pos.le
  have hη := D.size
  have hs := splitCost_nonneg T prof
  have e₁ := (D.face v θ).dchi_square (D.bounds v θ) t.property hϑ
  have e₂ := (H.normal_sized v θ t).smul (c := 3/2*K) (by positivity)
  have e₃ := ((D.optical_four v θ t).mul (H.components_four v θ t)).smul (c := 3*K) (by positivity)
  have e := ((e₁.add e₂ one_le_two).add e₃ one_le_two).of_le zero_le_one
    ((H.image_continuous v θ t ϑ).1 w) fun y => by
      rw [one_mul]
      exact ((D.sheet v θ t).component_le y _ w).trans
        ((H.first_le v θ t hϑ y).trans (le_abs_self _))
  refine e.mono ?_
  have h₁ : η*η ≤ η := mul_le_of_le_one_left hη.1 hη.2
  have h₂ : 30*K^2*splitCost T prof*(η*η) ≤ 30*K^2*splitCost T prof*η :=
    mul_le_mul_of_nonneg_left h₁ (by positivity)
  rw [firstCost]
  linarith

/-- The tail of the second source. -/
theorem Split.tail_entry (i : Fin 2) :
    Entry (fun y => D.envelope ϑ ((D.sheet v θ t).Φ y)) (D.secondTail U v θ t ϑ i) 5
      ((10*fourCost*K^2 + tailCost T prof) * η) := by
  have hK := D.K_pos.le
  have hη := D.size
  have hs := splitCost_nonneg T prof
  have hf := fourCost_pos.le
  have hc : Continuous (D.secondTail U v θ t ϑ i) :=
    sum_continuous ((H.image_continuous v θ t ϑ).2 i)
      (D.curvatureXi_bound v θ t hϑ i).weak.continuous
        (D.incoming_contracted v θ t hϑ i).weak.continuous fun y => by rw [secondTail]
  have hθ : θ ∈ (univ : Set Sphere) := mem_univ θ
  obtain ⟨⟨-,-,-,h₄,-⟩,-⟩ := sum_terms (D.bounds v θ).ordinary
  have e₁ := ((D.face v θ).dchi_square (D.bounds v θ) t.property hϑ).smul (c := 5) (by norm_num)
  have e₂ := (D.face v θ).tensor_sized (D.bounds v θ) t.property
    (screen_tensor (kappa_screen D.phase) hθ) h₄
  have e₃ := (((((D.optical_four v θ t).mul (D.optical_four v θ t)).smul (c := 13*K)
    (by positivity)).add (((D.optical_four v θ t).mul (H.components_four v θ t)).smul (c := 5*K)
      (by positivity)) one_le_two).add ((H.normal_sized v θ t).smul (c := 2*K) (by positivity))
        one_le_two)
  have hm (y : X) : |5 * D.mag θ (fun p => two (D.phase.dchi p θ (direction θ ϑ)))
      ((D.face v θ).Φ (t.val,y))| * |D.mag θ (fun p => AngularGeometry.one (D.phase.jet p θ).kappa)
        ((D.face v θ).Φ (t.val,y))| =
      5 * (D.mag θ (fun p => two (D.phase.dchi p θ (direction θ ϑ))) ((D.sheet v θ t).Φ y) *
        D.mag θ (fun p => AngularGeometry.one (D.phase.jet p θ).kappa) ((D.sheet v θ t).Φ y)) := by
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 5),D.sheet_Φ,
      abs_of_nonneg (show 0 ≤ D.mag θ (fun p => two (D.phase.dchi p θ (direction θ ϑ)))
        ((D.face v θ).Φ (t.val,y)) from D.phase.size_nonneg _),
      abs_of_nonneg (show 0 ≤ D.mag θ (fun p => AngularGeometry.one (D.phase.jet p θ).kappa)
        ((D.face v θ).Φ (t.val,y)) from D.phase.size_nonneg _),mul_assoc]
  refine (Entry.product hc (D.envelope_continuous v θ t ϑ) e₁ e₂ e₃ (fun y => ?_) (by norm_num)
    fun y => ?_).mono le_rfl ?_
  · rw [hm]
    exact (H.tail_le v θ t hϑ i y).trans (add_le_add le_rfl (le_abs_self _))
  · rw [hm]
    exact mul_le_mul_of_nonneg_left (D.envelope_parts ϑ ((D.sheet v θ t).Φ y)).2.2 (by norm_num)
  · have h₁ : η*η ≤ η := mul_le_of_le_one_left hη.1 hη.2
    have h₂ : (10*fourCost*K^2 + 1300*K^3 + 50*K^2*splitCost T prof)*(η*η) ≤
        (10*fourCost*K^2 + 1300*K^3 + 50*K^2*splitCost T prof)*η :=
      mul_le_mul_of_nonneg_left h₁ (by positivity)
    rw [tailCost]
    linarith

/-- The second source. -/
theorem Split.second_entry (i : Fin 2) :
    Entry (fun y => D.envelope ϑ ((D.sheet v θ t).Φ y)) (fun y => D.residualSecond U t
      ((D.sheet v θ t).Φ y) θ (direction θ ϑ) ((D.sheet v θ t).E y i)) (secondWeight K)
        (secondCost T prof * η) := by
  have h := ((H.tail_entry v θ t hϑ i).sub (D.curvatureXi_bound v θ t hϑ i)).sub
    ((D.incoming_contracted v θ t hϑ i).scale (1/2))
  have e (y : X) : D.secondTail U v θ t ϑ i y - D.curvatureXi ((D.sheet v θ t).Φ y) θ
      (direction θ ϑ) ((D.sheet v θ t).E y i) - 1/2 * (untwo (D.phase.DP θ (fun q => two
        (chiHat D.phase q θ)) ((D.sheet v θ t).Φ y) (D.phase.B ((D.sheet v θ t).Φ y) θ))).flip
          (D.phase.W ((D.sheet v θ t).Φ y) θ (direction θ ϑ)) ((D.sheet v θ t).E y i) =
      D.residualSecond U t ((D.sheet v θ t).Φ y) θ (direction θ ϑ) ((D.sheet v θ t).E y i) := by
    rw [secondTail]
    ring
  simp only [e] at h
  refine h.mono le_rfl (le_of_eq ?_)
  rw [secondCost]
  ring

end Prepared

end Curvature.Optical.MassiveShear
