import Curvature.Optical.FixedFace.Cap.Images

/-!
# Initial half-order norms of the optical projections

Lemma `st:fd109-1:energy-initial`. The images of the coframe under the projections to `Q(V,·)`,
`Q(V,V)`, `a_P` and `a_V` have length at most one, and the projection bound controls their
derivatives by the rotation of the coframe and of V. The multiplier estimate then bounds the
geometric half-order norms on the initial cut by the Fourier norms of the entries of k and of
`a^♭`, which are of size η.
-/

open Filter Function MeasureTheory Module Set Manifold IsManifold
open scoped ContDiff ENNReal Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Optical.FixedFace

open AngularGeometry (one one_apply two two_apply)
open Bel (ChartPoint ChartSpace)
open Chart (Form)
open CapBundle (mulCost mulCost_pos)
open Cylinder (Base domain)
open Heat.Plane (X)
open Lapse.Framed (len len_nonneg)
open NormalizedPhase.Interval
open PlaneEnergy (form)
open Projection
open Sharp.Frame (SlabField Smooth)
open ShortNull (flatHalf)
open Tensor (metricNorm)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

namespace Charts

variable {S Λ η K : ℝ} {B : Lapse.Data S Λ η} (C : Charts B K) (v : ℝ) {s : ℝ}
  (hs : s ∈ Ioc 0 S) {t : ℝ} (ht : t ∈ Icc 0 s) {z : Base}

local notation "𝓐" => C.cylinder v hs
local notation "𝓗" => C.plane v hs
local notation "D" => domain s

/-! ## The blocks of the coframe products -/

/-- The blocks of a bilinear form are not longer than the form. -/
theorem two_length (hz : z ∈ D) (Q : ChartPoint → Form ChartSpace) :
    (𝓗).length (normalTwo C v Q) z ≤ size (slotFrame B (C.faceIn v z)) (two (Q (C.faceIn v z))) ∧
      (𝓗).length (mixedTwo C v Q) z ≤
        size (slotFrame B (C.faceIn v z)) (two (Q (C.faceIn v z))) := by
  have h := size_insertion C v hs hz (slotFrame_ortho B (C.face_mem v hs hz))
    (two (Q (C.faceIn v z)))
  constructor
  · refine le_trans ?_ h.le
    rw [normalTwo_eq]
    exact (norm_le_size C v hs hz (form_planeField C v _ z)).trans
      ((size_row _ _).trans (size_row _ _))
  · refine le_trans ?_ h.le
    rw [mixedTwo_eq]
    exact (norm_le_size C v hs hz (form_planeField C v _ z)).trans (size_row _ _)

/-- The blocks of a covector are not longer than the covector. -/
theorem one_length (hz : z ∈ D) (a : ChartPoint → ChartSpace →L[ℝ] ℝ) :
    (𝓗).length (normalOne C v a) z ≤ size (slotFrame B (C.faceIn v z)) (one (a (C.faceIn v z))) ∧
      (𝓗).length (screenOne C v a) z ≤
        size (slotFrame B (C.faceIn v z)) (one (a (C.faceIn v z))) := by
  have h := size_insertion C v hs hz (slotFrame_ortho B (C.face_mem v hs hz))
    (one (a (C.faceIn v z)))
  constructor
  · refine le_trans ?_ h.le
    rw [normalOne_eq]
    exact (norm_le_size C v hs hz (form_planeField C v _ z)).trans (size_row _ _)
  · refine le_trans ?_ h.le
    rw [screenOne_eq]
    exact norm_le_size C v hs hz (form_planeField C v _ z)

theorem turn_axes (hz : z ∈ D) (a : Fin 2) :
    turnLength (s := s) C v z (0,(𝓐).axes z a) ≤ C.turnSize v hs z := C.turn_le v hs hz a.succ

/-- The derivatives of the blocks of `θ^i ⊗ θ^j` along a cut. -/
theorem pair_blocks (hz : z ∈ D) (a : Fin 2) (q : Fin 3 × Fin 3) :
    metricNorm ((𝓗).flat z)
        ((𝓗).cov (normalTwo C v (coframePair B q)) (0,(𝓐).axes z a) z) ≤ 4 * C.coframeSize v hs z ∧
      metricNorm ((𝓗).flat z) ((𝓗).cov (mixedTwo C v (coframePair B q)) (0,(𝓐).axes z a) z) ≤
        4 * C.coframeSize v hs z := by
  have hp := C.face_mem v hs hz
  have h := two_blocks C v hs (coframePair_smooth B q) hz (slotFrame_ortho B hp) (0,(𝓐).axes z a)
  have hM : size (slotFrame B (C.faceIn v z)) (nablaE B.toFramed
      (fun y => two (coframePair B q y)) (C.faceIn v z)
        (fderivWithin ℝ (C.faceIn v) D z (0,(𝓐).axes z a))) +
      2 * (turnLength (s := s) C v z (0,(𝓐).axes z a) *
        size (slotFrame B (C.faceIn v z)) (two (coframePair B q (C.faceIn v z)))) ≤
      4 * C.coframeSize v hs z := by
    rw [C.face_axes v hs hz,coframePair_length B hp,mul_one,coframeSize]
    have h₁ := C.coframe_two v hs hz a q
    have h₂ := C.turn_axes v hs hz a
    have h₃ := len_nonneg B.spatial (C.faceIn v z)
    have h₄ := C.turnSize_nonneg v hs z
    linarith only [h₁,h₂,h₃,h₄]
  exact ⟨h.1.trans hM,h.2.1.trans hM⟩

/-- The derivatives of the blocks of `θ^i` along a cut. -/
theorem single_blocks (hz : z ∈ D) (a : Fin 2) (i : Fin 3) :
    metricNorm ((𝓗).flat z)
        ((𝓗).cov (normalOne C v (coframe B i)) (0,(𝓐).axes z a) z) ≤ 4 * C.coframeSize v hs z ∧
      metricNorm ((𝓗).flat z)
        ((𝓗).cov (screenOne C v (coframe B i)) (0,(𝓐).axes z a) z) ≤ 4 * C.coframeSize v hs z := by
  have hp := C.face_mem v hs hz
  have h := one_blocks C v hs (coframe_smooth B i) hz (slotFrame_ortho B hp) (0,(𝓐).axes z a)
  have hM : size (slotFrame B (C.faceIn v z)) (nablaE B.toFramed
      (fun y => one (coframe B i y)) (C.faceIn v z)
        (fderivWithin ℝ (C.faceIn v) D z (0,(𝓐).axes z a))) +
      turnLength (s := s) C v z (0,(𝓐).axes z a) *
        size (slotFrame B (C.faceIn v z)) (one (coframe B i (C.faceIn v z))) ≤
      4 * C.coframeSize v hs z := by
    rw [C.face_axes v hs hz,coframe_length B hp,mul_one,coframeSize]
    have h₁ := C.coframe_one v hs hz a i
    have h₂ := C.turn_axes v hs hz a
    have h₃ := len_nonneg B.spatial (C.faceIn v z)
    have h₄ := C.turnSize_nonneg v hs z
    linarith only [h₁,h₂,h₃,h₄]
  exact ⟨h.1.trans hM,h.2.trans hM⟩

include hs in
theorem mixed_smooth {Q : ChartPoint → Form ChartSpace} (hQ : ContDiffOn ℝ ∞ Q (Lapse.slab S)) :
    Smooth s (mixedTwo C v Q) := by
  rw [mixedTwo_eq]
  exact planeField_smooth C v hs (row_smooth (insertion_smooth C v hs
    (R := fun y => two (Q y)) (two_smooth hQ)))

include hs in
theorem screen_smooth {a : ChartPoint → ChartSpace →L[ℝ] ℝ} (ha : ContDiffOn ℝ ∞ a (Lapse.slab S)) :
    Smooth s (screenOne C v a) := by
  rw [screenOne_eq]
  exact planeField_smooth C v hs (insertion_smooth C v hs (R := fun y => one (a y)) (one_smooth ha))

/-! ## The images in the section covectors -/

/-- The parts `θ^i(V)θ^j` and `θ^i` on the screens. -/
def screenImage : (Fin 3 × Fin 3) ⊕ Fin 3 → SlabField 0 1 :=
  Sum.elim (fun q => mixedTwo C v (coframePair B q)) fun i => screenOne C v (coframe B i)

/-- The parts `θ^i(V)θ^j(V)` and `θ^i(V)`. -/
def normalImage : (Fin 3 × Fin 3) ⊕ Fin 3 → ChartPoint → ℝ :=
  Sum.elim (fun q p => coframePair B q p (V B C.U p) (V B C.U p))
    fun i p => coframe B i p (V B C.U p)

/-- The entries `k_ij` and `a_i`. -/
def allEntries (B : Lapse.Data S Λ η) : (Fin 3 × Fin 3) ⊕ Fin 3 → ChartPoint → ℝ :=
  Sum.elim (secondEntries B) B.aa

include hs in
theorem screenImage_smooth (j) : Smooth s (C.screenImage v j) := by
  rcases j with q | i
  · exact C.mixed_smooth v hs (coframePair_smooth B q)
  · exact C.screen_smooth v hs (coframe_smooth B i)

theorem screenImage_length (hz : z ∈ D) (j) : (𝓗).length (C.screenImage v j) z ≤ 1 := by
  have hp := C.face_mem v hs hz
  rcases j with q | i
  · exact ((C.two_length v hs hz (coframePair B q)).2).trans (coframePair_length B hp q).le
  · exact ((C.one_length v hs hz (coframe B i)).2).trans (coframe_length B hp i).le

theorem screenImage_cov (hz : z ∈ D) (a : Fin 2) (j) : metricNorm ((𝓗).flat z)
    ((𝓗).cov (C.screenImage v j) (0,(𝓐).axes z a) z) ≤ 4 * C.coframeSize v hs z := by
  rcases j with q | i
  · exact (C.pair_blocks v hs hz a q).2
  · exact (C.single_blocks v hs hz a i).2

theorem normalImage_smooth (j) : ContDiffOn ℝ ∞ (C.normalImage j) (Lapse.slab S) := by
  have hV := C.V_smooth.smooth
  rcases j with q | i
  · exact ((coframePair_smooth B q).clm_apply hV).clm_apply hV
  · exact (coframe_smooth B i).clm_apply hV

include hs in
theorem normalImage_length (hz : z ∈ D) (j) : |C.normalImage j (C.faceIn v z)| ≤ 1 := by
  have hp := C.face_mem v hs hz
  have hn (f : Base → ℝ) : (𝓗).length (scalar f) z = |f z| := by
    refine (norm_array (H := 𝓗) (C.plane_axes v hs hz) (scalar f z)).trans ?_
    rw [DivCurl.arrayNorm,Fintype.sum_unique,form_scalar,Real.sqrt_sq_eq_abs]
  rcases j with q | i
  · refine (hn fun z => C.normalImage (.inl q) (C.faceIn v z)).symm.trans_le ?_
    exact ((C.two_length v hs hz (coframePair B q)).1).trans (coframePair_length B hp q).le
  · refine (hn fun z => C.normalImage (.inr i) (C.faceIn v z)).symm.trans_le ?_
    exact ((C.one_length v hs hz (coframe B i)).1).trans (coframe_length B hp i).le

theorem normalImage_cov (hz : z ∈ D) (a : Fin 2) (j) : metricNorm ((𝓗).flat z)
    ((𝓗).cov (scalar fun z => C.normalImage j (C.faceIn v z)) (0,(𝓐).axes z a) z) ≤
      4 * C.coframeSize v hs z := by
  rcases j with q | i
  · exact (C.pair_blocks v hs hz a q).1
  · exact (C.single_blocks v hs hz a i).1

/-! ## The five fields as combinations -/

/-- The signs of the entries in `κ`, `κ̄` and `δ-a_V`. -/
def signs (e : ℝ) : (Fin 3 × Fin 3) ⊕ Fin 3 → ℝ := Sum.elim (fun _ => 1) fun _ => e

theorem signs_le {e : ℝ} (he : |e| ≤ 1) (j) : |signs e j| ≤ 1 := by
  rcases j with q | i
  · exact (abs_one).le
  · exact he

private theorem sum_entry {J κ : Type*} [Fintype J] [Fintype κ] (c : J → ℝ)
    (f : J → EuclideanSpace ℝ κ) (I : κ) : (∑ j, c j • f j) I = ∑ j, c j * f j I := by
  simp only [WithLp.ofLp_sum,Finset.sum_apply,PiLp.smul_apply,smul_eq_mul]

theorem section_entry (F : SlabField 0 1) (x : X) (I : Fin 1 → Fin 2) :
    (C.sectionFrame v hs ht).entries (fun y => form (F (t,y))) x I =
      form (F (t,x)) ((𝓐).axes (t,x) ∘ I) :=
  congrArg (form (F (t,x))) (funext fun k => C.section_frame v hs ht (I k) x)

/-- The value of a part on a screen vector. -/
def partValue (p : ChartPoint) (w : ChartSpace) : (Fin 3 × Fin 3) ⊕ Fin 3 → ℝ :=
  Sum.elim (fun q => coframePair B q p (V B C.U p) w) fun i => coframe B i p w

theorem screenImage_apply (z : Base) (w : Fin 1 → X) (j) : form (C.screenImage v j z) w =
    C.partValue (C.faceIn v z) (slope C v z (w 0)) j := by
  rcases j with q | i
  · exact form_covector (z := z) (fun z => (coframePair B q (C.faceIn v z)
      (V B C.U (C.faceIn v z))).comp (slope C v z)) w
  · exact form_covector (z := z) (fun z => (coframe B i (C.faceIn v z)).comp (slope C v z)) w

theorem part_combination (e : ℝ) {p : ChartPoint} (hp : p ∈ Lapse.slab S) (w : ChartSpace) :
    C.kappa p w + e * acceleration B p w =
      ∑ j, signs e j * allEntries B j p * C.partValue p w j := by
  have h : C.kappa p w = B.product.k p (V B C.U p) w := rfl
  rw [Fintype.sum_sum_type,h,second_coframe B hp,acceleration_coframe B hp]
  simp only [sum_apply,smul_apply,smul_eq_mul,Finset.mul_sum,signs,allEntries,partValue,
    Sum.elim_inl,Sum.elim_inr,one_mul,mul_assoc]

theorem screen_combination (e : ℝ) (x : X) :
    (C.sectionFrame v hs ht).entries (fun y => form
        ((C.faceField v fun p => one (C.kappa p + e • acceleration B p)) (t,y))) x =
      ∑ j, (signs e j * allEntries B j (C.faceIn v (t,x))) •
        (C.sectionFrame v hs ht).entries (fun y => form (C.screenImage v j (t,y))) x := by
  refine PiLp.ext fun I => ?_
  rw [sum_entry]
  simp only [C.section_entry v hs ht,C.screenImage_apply v,C.form_faceField v]
  exact C.part_combination e (C.face_mem v hs (cut_mem ht x)) _

theorem normal_combination (x : X) :
    (C.sliceFrame v hs ht).entries (fun y => slabScalar C.deltaMinus (C.faceIn v (t,y))) x =
      ∑ j, (signs (-1) j * allEntries B j (C.faceIn v (t,x))) •
        (C.sliceFrame v hs ht).entries
          (fun y => slabScalar (C.normalImage j) (C.faceIn v (t,y))) x := by
  have hp := C.face_mem v hs (cut_mem ht x)
  refine PiLp.ext fun I => ?_
  rw [sum_entry]
  change _ = ∑ j, (signs (-1) j * allEntries B j (C.faceIn v (t,x))) *
    C.normalImage j (C.faceIn v (t,x))
  rw [Fintype.sum_sum_type]
  change B.product.k (C.faceIn v (t,x)) (V B C.U (C.faceIn v (t,x))) (V B C.U (C.faceIn v (t,x))) -
    acceleration B (C.faceIn v (t,x)) (V B C.U (C.faceIn v (t,x))) = _
  rw [second_coframe B hp,acceleration_coframe B hp]
  simp only [sum_apply,smul_apply,smul_eq_mul]
  rw [sub_eq_add_neg,← Finset.sum_neg_distrib]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun q _ => ?_)
    (Finset.sum_congr rfl fun i _ => ?_)
  · change _ = (1 * secondEntries B q (C.faceIn v (t,x))) * _
    rw [one_mul]
    rfl
  · change _ = (-1 * B.aa i (C.faceIn v (t,x))) * _
    rw [neg_one_mul,neg_mul]
    rfl

end Charts
end Curvature.Optical.FixedFace
