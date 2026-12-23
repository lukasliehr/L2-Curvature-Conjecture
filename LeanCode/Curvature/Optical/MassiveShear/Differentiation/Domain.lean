import Curvature.Optical.MassiveShear.Differentiation.Identify

/-!
# Smooth sections in the domain of the block

For `st:a19-massive-shear:differentiation`. A smooth section of the second block which is square
integrable together with its block expression belongs to `H¹` of the cut and to the domain of the
closed block. For the components of screen tensors at one angle it is enough that the tensors and
their projected derivatives along the slice are square integrable, since the frame vectors are
bounded.
-/

open MeasureTheory Set
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Optical.MassiveShear

open Angular (Sphere Space)
open Heat.Parameter (Time)
open Massive (W₂ block₂ Covector shift Area)
open Massive.Graph (Solves localClass_smooth)
open Sharp (X)
open Sharp.Frame (Word)

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 160000

/-! ### Sections with a square integrable block expression -/

theorem block_expr_add (L : Massive.Plane) {u w : X → W₂} (hu : ContDiff ℝ ∞ u)
    (hw : ContDiff ℝ ∞ w) : block₂.expr L (u + w) = block₂.expr L u + block₂.expr L w := by
  funext y
  have h := congrFun (block₂.grad_add L hu hw) y
  change block₂.A (block₂.grad L (u + w) y) = block₂.A (block₂.grad L u y) +
    block₂.A (block₂.grad L w y)
  rw [h,Pi.add_apply,map_add]

theorem block_expr_smul (L : Massive.Plane) {u : X → W₂} (hu : ContDiff ℝ ∞ u) (c : ℂ) :
    block₂.expr L (c • u) = c • block₂.expr L u := by
  funext y
  have h := congrFun (block₂.grad_smul L hu c) y
  change block₂.A (block₂.grad L (c • u) y) = c • block₂.A (block₂.grad L u y)
  rw [h,Pi.smul_apply,map_smul]

section Domain

variable {K : ℝ} {T : Thresholds K} {prof : Heat.Profiles} {S h η : ℝ}
    (D : Prepared K T prof S h η) (v : ℝ) (θ : Sphere) (t : Time S)

/-- The classes of a smooth section and of its block expression lie in the closed graph. -/
theorem Prepared.classes_graph {w : X → W₂} (hw : ContDiff ℝ ∞ w) {u z : Area (D.cut v θ t) W₂}
    (hu : ⇑u =ᵐ[(D.cut v θ t).area] w)
    (hz : ⇑z =ᵐ[(D.cut v θ t).area] block₂.expr (D.cut v θ t) w) :
    (u,z) ∈ (block₂.core (D.cut v θ t)).closure.graph := by
  obtain ⟨M,hM⟩ := T.second (D.plane v θ t) D.small_c
  refine (hM.graph.maximal _ _).mp ?_
  rw [Solves,localClass_smooth hw hu,block₂.weakExpr_smooth _ hw,
    localClass_smooth (block₂.expr_smooth _ hw) hz]

/-- A smooth section of the second block on a cut which is square integrable together with its
block expression. -/
structure Prepared.InDomain (w : X → W₂) : Prop where
  smooth : ContDiff ℝ ∞ w
  memLp : MemLp w 2 (D.cut v θ t).area
  expr : MemLp (block₂.expr (D.cut v θ t) w) 2 (D.cut v θ t).area

namespace Prepared.InDomain

variable {D v θ t} {w w' : X → W₂}

theorem add (hw : D.InDomain v θ t w) (hw' : D.InDomain v θ t w') : D.InDomain v θ t (w + w') :=
  ⟨hw.smooth.add hw'.smooth,hw.memLp.add hw'.memLp,by
    rw [block_expr_add _ hw.smooth hw'.smooth]
    exact hw.expr.add hw'.expr⟩

theorem smul (hw : D.InDomain v θ t w) (c : ℂ) : D.InDomain v θ t (c • w) :=
  ⟨hw.smooth.const_smul c,hw.memLp.const_smul c,by
    rw [block_expr_smul _ hw.smooth]
    exact hw.expr.const_smul c⟩

theorem sub (hw : D.InDomain v θ t w) (hw' : D.InDomain v θ t w') : D.InDomain v θ t (w - w') := by
  have he : w - w' = w + (-1 : ℂ) • w' := by
    rw [neg_one_smul,sub_eq_add_neg]
  rw [he]
  exact hw.add (hw'.smul _)

/-- The area class of the section. -/
def cls (hw : D.InDomain v θ t w) : Area (D.cut v θ t) W₂ := hw.memLp.toLp w

theorem cls_ae (hw : D.InDomain v θ t w) : ⇑hw.cls =ᵐ[(D.cut v θ t).area] w := hw.memLp.coeFn_toLp

/-- The area class of the block expression. -/
def image (hw : D.InDomain v θ t w) : Area (D.cut v θ t) W₂ := hw.expr.toLp _

theorem image_ae (hw : D.InDomain v θ t w) :
    ⇑hw.image =ᵐ[(D.cut v θ t).area] block₂.expr (D.cut v θ t) w := hw.expr.coeFn_toLp

/-- The class of the section lies in the domain of the closed block, which acts as the pointwise
expression. -/
theorem graph (hw : D.InDomain v θ t w) :
    (hw.cls,hw.image) ∈ (block₂.core (D.cut v θ t)).closure.graph :=
  D.classes_graph v θ t hw.smooth hw.cls_ae hw.image_ae

/-- The class of the section belongs to `H¹` of the cut. -/
theorem mem_H1 (hw : D.InDomain v θ t w) : hw.cls ∈ block₂.H1 (D.cut v θ t) := by
  obtain ⟨M,hM⟩ := T.second (D.plane v θ t) D.small_c
  have h := LinearPMap.mem_domain_of_mem_graph hw.graph
  rwa [hM.graph.domain] at h

/-- The image of the section under `D + i` is square integrable. -/
theorem shifted_memLp (hw : D.InDomain v θ t w) :
    MemLp (shifted (D.cut v θ t) w) 2 (D.cut v θ t).area := by
  have h : MemLp (block₂.expr (D.cut v θ t) w + Complex.I • w) 2 (D.cut v θ t).area :=
    hw.expr.add (hw.memLp.const_smul Complex.I)
  exact h.ae_eq (.of_forall fun _ => rfl)

/-- The class of the section solves the shifted equation for the class of `(D + i)w`. -/
theorem solves (hw : D.InDomain v θ t w) {z : Area (D.cut v θ t) W₂}
    (hz : ⇑z =ᵐ[(D.cut v θ t).area] shifted (D.cut v θ t) w) :
    (hw.cls,z) ∈ (shift (block₂.core (D.cut v θ t)).closure Complex.I).graph := by
  refine mem_shift.mpr ?_
  have h : z - Complex.I • hw.cls = hw.image := by
    refine Lp.ext (((Lp.coeFn_sub _ _).trans ?_).trans hw.image_ae.symm)
    filter_upwards [hz,Lp.coeFn_smul Complex.I hw.cls,hw.cls_ae] with y h₁ h₂ h₃
    rw [Pi.sub_apply,h₁,h₂,Pi.smul_apply,h₃]
    exact add_sub_cancel_right _ _
  rw [h]
  exact hw.graph

/-- The section is the image of the class of `(D + i)w` under the inverse of the shifted block. -/
theorem eq_inverse (hw : D.InDomain v θ t w) {z : Area (D.cut v θ t) W₂}
    (hz : ⇑z =ᵐ[(D.cut v θ t).area] shifted (D.cut v θ t) w) : hw.cls = D.inverse v θ t z :=
  D.inverse_unique v θ (hw.solves hz)

end Prepared.InDomain

end Domain

/-! ### Components of screen tensors -/

theorem euclidean_norm_le_sum {ι : Type*} [Fintype ι] (a : EuclideanSpace ℂ ι) :
    ‖a‖ ≤ ∑ i, ‖a i‖ := by
  rw [EuclideanSpace.norm_eq]
  exact Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun _ _ => norm_nonneg _,
    Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => norm_nonneg _⟩

theorem gradient_norm_le (g : Sobolev.Gradient 2 W₂) : ‖g‖ ≤ ∑ i, ‖g i‖ := by
  rw [PiLp.norm_eq_of_L2]
  exact Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun _ _ => norm_nonneg _,
    Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => norm_nonneg _⟩

/-- The components of tensors in a bounded frame are bounded by the tensors. -/
theorem Sheet.pair_norm_le : ∃ M : ℝ, 0 ≤ M ∧ ∀ {S : ℝ} {G : Geometry S} {t : ℝ} {θ : Sphere}
    (C : Sheet G t θ) (y : X) (U : (ℝ × Space) [×2]→L[ℝ] ℝ) (V : (ℝ × Space) [×1]→L[ℝ] ℝ) (c : ℝ),
      1 ≤ c → (∀ i, ‖C.E y i‖ ≤ c) → ‖C.pair U V y‖ ≤ M * c^2 * (‖U‖ + ‖V‖) := by
  let N : ℝ := (Fintype.card (Word 2) : ℝ) + 2
  refine ⟨‖fibreOf‖ * N,by positivity,fun C y U V c hc hE => ?_⟩
  have hc₀ : 0 ≤ c := zero_le_one.trans hc
  let a : Hodge.Components ℂ 2 := WithLp.toLp 2 fun w => (U fun i => C.E y (w i) : ℂ)
  let b : Covector := WithLp.toLp 2 fun i => (V ![C.E y i] : ℂ)
  have h₀ : C.pair U V y = fibreOf (a,b) := rfl
  have h₁ : ‖a‖ ≤ N * (c^2 * (‖U‖ + ‖V‖)) := by
    have h₂ (w : Word 2) : ‖a w‖ ≤ c^2 * (‖U‖ + ‖V‖) := by
      change ‖((U fun i => C.E y (w i) : ℝ) : ℂ)‖ ≤ _
      rw [Complex.norm_real]
      refine (U.le_opNorm _).trans ?_
      rw [Fin.prod_univ_two]
      have h₃ : ‖C.E y (w 0)‖ * ‖C.E y (w 1)‖ ≤ c^2 := by
        rw [sq]
        exact mul_le_mul (hE _) (hE _) (norm_nonneg _) hc₀
      calc _ ≤ ‖U‖ * c^2 := mul_le_mul_of_nonneg_left h₃ (norm_nonneg _)
        _ ≤ _ := by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _)) (sq_nonneg c)
    refine (euclidean_norm_le_sum a).trans ((Finset.sum_le_sum fun w _ => h₂ w).trans ?_)
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_two) (by positivity)
  have h₂ : ‖b‖ ≤ N * (c^2 * (‖U‖ + ‖V‖)) := by
    have h₃ (i : Fin 2) : ‖b i‖ ≤ c^2 * (‖U‖ + ‖V‖) := by
      change ‖((V ![C.E y i] : ℝ) : ℂ)‖ ≤ _
      rw [Complex.norm_real]
      refine (V.le_opNorm _).trans ?_
      rw [Fin.prod_univ_one]
      calc _ ≤ ‖V‖ * c := mul_le_mul_of_nonneg_left (hE i) (norm_nonneg _)
        _ ≤ ‖V‖ * c^2 := mul_le_mul_of_nonneg_left (by nlinarith) (norm_nonneg _)
        _ ≤ _ := by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg _)) (sq_nonneg c)
    refine (euclidean_norm_le_sum b).trans ((Finset.sum_le_sum fun i _ => h₃ i).trans ?_)
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_fin]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (Nat.cast_nonneg _)) (by positivity)
  rw [h₀]
  refine (fibreOf.le_opNorm _).trans ?_
  rw [Prod.norm_mk]
  refine (mul_le_mul_of_nonneg_left (max_le h₁ h₂)
    (ContinuousLinearMap.opNorm_nonneg _)).trans (le_of_eq ?_)
  ring

/-- The orthonormal frames of the cuts are bounded, uniformly over the slab. -/
theorem Geometry.Exterior.frame_bounded {S : ℝ} {G : Geometry S} (h : G.Exterior) :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ {t : ℝ} {θ : Sphere} (C : Sheet G t θ) (y : X) (i : Fin 2),
      ‖C.E y i‖ ≤ c := by
  obtain ⟨Λ,h₁,hΛ⟩ := h.pinched
  refine ⟨Λ,h₁,fun {t θ} C y i => ?_⟩
  have h₂ : G.slab.metric (C.Φ y) (C.E y i) (C.E y i) = 1 := by
    simpa using (C.screenPair y).pair i i
  rw [PhaseSlab.metric_slice] at h₂
  have h₃ : (C.E y i).1 = 0 := rfl
  rw [h₃,mul_zero,zero_add] at h₂
  have h₄ := (hΛ t C.time (C.κ y)).2 (C.E y i).2
  have h₅ : Λ⁻¹ * ‖(C.E y i).2‖^2 ≤ 1 := h₄.trans h₂.le
  have hp : 0 < Λ := one_pos.trans_le h₁
  have h₆ : ‖(C.E y i).2‖^2 ≤ Λ := by
    rwa [inv_mul_le_iff₀ hp,mul_one] at h₅
  have h₇ : ‖C.E y i‖ = ‖(C.E y i).2‖ := by
    rw [Prod.norm_def,h₃,norm_zero]
    exact max_eq_right (norm_nonneg _)
  rw [h₇]
  nlinarith [norm_nonneg (C.E y i).2]

theorem memLp_of_norm_le {E F F' : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedAddCommGroup F'] {μ : Measure X} {f : X → E} {a : X → F} {b : X → F'} {M : ℝ}
    (hf : AEStronglyMeasurable f μ) (ha : MemLp a 2 μ) (hb : MemLp b 2 μ)
    (h : ∀ y, ‖f y‖ ≤ M * (‖a y‖ + ‖b y‖)) : MemLp f 2 μ :=
  (ha.norm.add hb.norm).of_le_mul (c := M) hf (.of_forall fun y => (h y).trans (le_of_eq (by
    rw [Pi.add_apply,Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))])))

/-- The components of screen tensors at one angle and their block expression are square integrable
if the tensors and their projected derivatives along the slice are. -/
theorem Sheet.tensors_memLp {S : ℝ} {G : Geometry S} {t : ℝ} {θ : Sphere} (C : Sheet G t θ) {c : ℝ}
    (hc : 1 ≤ c) (hE : ∀ y i, ‖C.E y i‖ ≤ c) {T₂ : ℝ × Space → (ℝ × Space) [×2]→L[ℝ] ℝ}
    {T₁ : ℝ × Space → (ℝ × Space) [×1]→L[ℝ] ℝ} (hT₂ : G.phase.ScreenTensor θ T₂)
    (hT₁ : G.phase.ScreenTensor θ T₁)
    (hs : ∀ y, (G.phase.jet (C.Φ y) θ).stf (T₂ (C.Φ y)) = T₂ (C.Φ y))
    {L₂ : X → Space →L[ℝ] (ℝ × Space) [×2]→L[ℝ] ℝ}
    {L₁ : X → Space →L[ℝ] (ℝ × Space) [×1]→L[ℝ] ℝ}
    (hL₂ : ∀ y w, G.phase.DP θ T₂ (C.Φ y) (0,w) = L₂ y w)
    (hL₁ : ∀ y w, G.phase.DP θ T₁ (C.Φ y) (0,w) = L₁ y w) {μ : Measure X}
    (m₂ : MemLp (fun y => T₂ (C.Φ y)) 2 μ) (m₁ : MemLp (fun y => T₁ (C.Φ y)) 2 μ)
    (n₂ : MemLp L₂ 2 μ) (n₁ : MemLp L₁ 2 μ) :
    ContDiff ℝ ∞ (C.tensors T₂ T₁) ∧ MemLp (C.tensors T₂ T₁) 2 μ ∧
      MemLp (block₂.expr C.L (C.tensors T₂ T₁)) 2 μ := by
  obtain ⟨M,hM,hp⟩ := Sheet.pair_norm_le
  have hsm : ContDiff ℝ ∞ (C.tensors T₂ T₁) := C.tensors_smooth hT₂ hT₁
  have hc₀ : 0 ≤ c := zero_le_one.trans hc
  have hg (y : X) (i : Fin 2) : ‖block₂.grad C.L (C.tensors T₂ T₁) y i‖ ≤
      M * c^2 * c * (‖L₂ y‖ + ‖L₁ y‖) := by
    have h₁ := C.grad_tensors y hT₂ hT₁ hs i
    have he : C.E y i = (0,(C.E y i).2) := rfl
    rw [C.pair_ext y h₁.1 h₁.2]
    refine (hp C y _ _ c hc (hE y)).trans ?_
    have h₃ : ‖(C.E y i).2‖ ≤ c := (norm_snd_le _).trans (hE y i)
    have h₄ : ‖G.phase.DP θ T₂ (C.Φ y) (C.E y i)‖ ≤ ‖L₂ y‖ * c := by
      rw [he,hL₂]
      exact ((L₂ y).le_opNorm _).trans (mul_le_mul_of_nonneg_left h₃
        (ContinuousLinearMap.opNorm_nonneg _))
    have h₅ : ‖G.phase.DP θ T₁ (C.Φ y) (C.E y i)‖ ≤ ‖L₁ y‖ * c := by
      rw [he,hL₁]
      exact ((L₁ y).le_opNorm _).trans (mul_le_mul_of_nonneg_left h₃
        (ContinuousLinearMap.opNorm_nonneg _))
    refine (mul_le_mul_of_nonneg_left (add_le_add h₄ h₅) (by positivity)).trans (le_of_eq ?_)
    ring
  have he (y : X) : ‖block₂.expr C.L (C.tensors T₂ T₁) y‖ ≤
      ‖block₂.A‖ * (2 * (M * c^2 * c)) * (‖L₂ y‖ + ‖L₁ y‖) := by
    refine (block₂.A.le_opNorm (block₂.grad C.L (C.tensors T₂ T₁) y)).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ((gradient_norm_le _).trans
      ((Finset.sum_le_sum fun i _ => hg y i).trans (le_of_eq ?_)))
        (ContinuousLinearMap.opNorm_nonneg _)
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_fin]
    push_cast
    ring
  have hx : ContDiff ℝ ∞ (block₂.expr C.L (C.tensors T₂ T₁)) := block₂.expr_smooth C.L hsm
  exact ⟨hsm,memLp_of_norm_le hsm.continuous.aestronglyMeasurable m₂ m₁
      fun y => hp C y _ _ c hc (hE y),
    memLp_of_norm_le (a := L₂) (b := L₁) (M := ‖block₂.A‖ * (2 * (M * c^2 * c)))
      hx.continuous.aestronglyMeasurable n₂ n₁ he⟩

/-- The components of square integrable screen tensors with square integrable projected derivatives
belong to the domain of the block. -/
theorem Prepared.inDomain_tensors {K : ℝ} {T : Thresholds K} {prof : Heat.Profiles} {S h η : ℝ}
    (D : Prepared K T prof S h η) (v : ℝ) (θ : Sphere) (t : Time S)
    {T₂ : ℝ × Space → (ℝ × Space) [×2]→L[ℝ] ℝ} {T₁ : ℝ × Space → (ℝ × Space) [×1]→L[ℝ] ℝ}
    (hT₂ : D.phase.ScreenTensor θ T₂) (hT₁ : D.phase.ScreenTensor θ T₁)
    (hs : ∀ y, (D.phase.jet ((D.sheet v θ t).Φ y) θ).stf (T₂ ((D.sheet v θ t).Φ y)) =
      T₂ ((D.sheet v θ t).Φ y))
    {L₂ : X → Space →L[ℝ] (ℝ × Space) [×2]→L[ℝ] ℝ}
    {L₁ : X → Space →L[ℝ] (ℝ × Space) [×1]→L[ℝ] ℝ}
    (hL₂ : ∀ y w, D.phase.DP θ T₂ ((D.sheet v θ t).Φ y) (0,w) = L₂ y w)
    (hL₁ : ∀ y w, D.phase.DP θ T₁ ((D.sheet v θ t).Φ y) (0,w) = L₁ y w)
    (m₂ : MemLp (fun y => T₂ ((D.sheet v θ t).Φ y)) 2 (D.cut v θ t).area)
    (m₁ : MemLp (fun y => T₁ ((D.sheet v θ t).Φ y)) 2 (D.cut v θ t).area)
    (n₂ : MemLp L₂ 2 (D.cut v θ t).area) (n₁ : MemLp L₁ 2 (D.cut v θ t).area) :
    D.InDomain v θ t ((D.sheet v θ t).tensors T₂ T₁) := by
  obtain ⟨c,hc,hE⟩ := D.exterior.frame_bounded
  obtain ⟨h₁,h₂,h₃⟩ := (D.sheet v θ t).tensors_memLp hc (hE (D.sheet v θ t)) hT₂ hT₁ hs hL₂ hL₁
    m₂ m₁ n₂ n₁
  exact ⟨h₁,h₂,h₃⟩

end Curvature.Optical.MassiveShear
