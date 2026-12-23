import Curvature.Optical.FixedFace.Broad.Transfer

/-!
# First angular estimates with broad ray coefficients: the theorem

`st:first-angular:broad-transfer:main`. The magnitudes of the second and third display are at most
`40K` times the sum of the face lengths, and `Lp` and `D_LW` are at most `10K` times the size
`|χ|+|d|+|κ̄|+|ζ|`. Restriction to an arbitrary part of the face only decreases the norms.
-/

open MeasureTheory Set
open scoped ContDiff ENNReal NNReal
noncomputable section

namespace Curvature.Optical.FixedFace

open AngularGeometry (ChartNorm)
open Cylinder (Base domain)
open Sharp.Frame (SlabField Smooth)

namespace TransferCase

variable {K Λ : ℝ}

/-- The size `η+e` of the last display. -/
def raySize (c : TransferCase K Λ) : ℝ≥0∞ := ENNReal.ofReal (c.η+c.e)

theorem cap_p (c : TransferCase K Λ) : c.I.capNorm ⊤ .p ≤ ENNReal.ofReal (K*c.η) :=
  (le_add_right le_rfl).trans c.angularCap

theorem Q_row (hK : 0 ≤ K) {m : TurnLength}
    (hm : ∀ (c : TransferCase K Λ), ∀ y ∈ domain c.s,
      c.I.length m (c.I.point y) ≤ 10*K*c.I.rays y) :
    (fun c : TransferCase K Λ => c.I.norm univ .Q m) ≲ raySize := by
  refine .of_real (10*K) fun c => ((FaceDirection.norm_gauge univ (hm c)).trans
    (FaceDirection.gauge_mul c.I.rays_continuous (by positivity))).trans (mul_le_mul_right ?_ _)
  have n (i : Fin 7) := c.I.leaf.length_continuous (c.I.first_smooth i)
  have q (i : Fin 7) : c.I.gauge .Q (c.I.leaf.length (c.I.first i)) = c.I.leaf.Q (c.I.first i) :=
    c.I.leaf.eval_Q (c.I.first_smooth i)
  have h : c.I.gauge .Q c.I.rays ≤ c.I.raySum := by
    refine (FaceDirection.gauge_add (((n 0).add (n 4)).add (n 3)) (n 1)).trans ?_
    refine add_le_add ((FaceDirection.gauge_add ((n 0).add (n 4)) (n 3)).trans
      (add_le_add ((FaceDirection.gauge_add (n 0) (n 4)).trans
        (add_le_add (q 0).le (q 4).le)) (q 3).le)) (q 1).le
  exact (h.trans c.ray).trans (ENNReal.ofReal_le_ofReal (by linarith [c.eta_mem.1]))

theorem top_row : (fun c : TransferCase K Λ => c.I.norm univ .top .p) ≲ raySize := by
  refine .of_real (2*K) fun c => ?_
  rw [raySize,← ENNReal.ofReal_mul (by linarith [c.K_nonneg])]
  refine (FaceDirection.norm_gauge univ fun y hy =>
    c.I.lapse_point c.nonneg c.ray c.cap_p hy).trans ?_
  exact essSup_le_of_ae_le _ (.of_forall fun _ => le_rfl)

section Rows

variable (hK : 1 ≤ K) (hΛ : 1 ≤ Λ)
include hK hΛ

theorem S_sizes : (fun c : TransferCase K Λ => c.I.gauge .S c.I.sizes) ≲ size := by
  have h₀ : (fun c : TransferCase K Λ => ∑ i, c.I.leaf.S (c.I.first i)) ≲ size := by
    simp only [Fin.sum_univ_seven]
    have o (j : Fin 7) := (ordinary hK hΛ j).2.1
    exact ((((((o 0).add (o 1)).add (o 2)).add (o 3)).add (o 4)).add (o 5)).add (o 6)
  refine .le_of (fun c => ?_) (((h₀.add (incoming_S hK hΛ)).add (S_C hK hΛ)).add (S_Z hK hΛ))
  have n (i : Fin 7) := c.I.leaf.length_continuous (c.I.first_smooth i)
  have e {r : ℕ} {F : SlabField 0 r} (hF : Smooth c.s F) :
    c.I.gauge .S (c.I.leaf.length F) = c.I.leaf.S F := c.I.leaf.eval_S hF
  have s₀ := c.I.leaf.length_continuous c.I.incoming_smooth
  have s₁ := c.I.leaf.length_continuous c.I.faceC_smooth
  have s₂ := c.I.leaf.length_continuous c.I.faceZ_smooth
  have hs := continuousOn_finsetSum Finset.univ fun i _ => n i
  refine (FaceDirection.gauge_add ((hs.add s₀).add s₁) s₂).trans ?_
  refine add_le_add ((FaceDirection.gauge_add (hs.add s₀) s₁).trans (add_le_add
    ((FaceDirection.gauge_add hs s₀).trans (add_le_add ?_ (e c.I.incoming_smooth).le))
      (e c.I.faceC_smooth).le)) (e c.I.faceZ_smooth).le
  exact (FaceDirection.gauge_sum _ n).trans
    (Finset.sum_le_sum fun i _ => (e (c.I.first_smooth i)).le)

theorem S_row {m : TurnLength} (hm : ∀ (c : TransferCase K Λ), ∀ y ∈ domain c.s,
    c.I.length m (c.I.point y) ≤ 40*K*c.I.sizes y) :
    (fun c : TransferCase K Λ => c.I.norm univ .S m) ≲ size := by
  refine Dominated.trans (.of_real (40*K) fun c => (FaceDirection.norm_gauge univ (hm c)).trans
    (FaceDirection.gauge_mul ?_ (by positivity))) (S_sizes hK hΛ)
  exact (((continuousOn_finsetSum Finset.univ fun i _ =>
    c.I.leaf.length_continuous (c.I.first_smooth i)).add
      (c.I.leaf.length_continuous c.I.incoming_smooth)).add
        (c.I.leaf.length_continuous c.I.faceC_smooth)).add
          (c.I.leaf.length_continuous c.I.faceZ_smooth)

/-- A length which is at most twice the sum of the sizes is a row. -/
theorem S_part {m : TurnLength} (hm : ∀ (c : TransferCase K Λ), ∀ y ∈ domain c.s,
    c.I.length m (c.I.point y) ≤ 2*c.I.sizes y) :
    (fun c : TransferCase K Λ => c.I.norm univ .S m) ≲ size :=
  S_row hK hΛ fun c y hy => (hm c y hy).trans (mul_le_mul_of_nonneg_right (by linarith)
    (c.I.sizes_nonneg y))

/-- The second display on the whole face. -/
theorem second_display : (fun c : TransferCase K Λ => c.I.norm univ .S .C + c.I.norm univ .S .Z +
    c.I.norm univ .S .chi + c.I.norm univ .S .zeta + c.I.norm univ .S .DW +
      (c.I.norm univ .S .slope + c.I.norm univ .S .rate) +
        (c.I.norm univ .two .LC + c.I.norm univ .two .LZ)) ≲ size := by
  have hC := S_part hK hΛ (m := .C) fun c y hy => by
    rw [← c.I.faceC_length hy]
    linarith [(c.I.single_sizes (y := y)).2.2.1,c.I.sizes_nonneg y]
  have hZ := S_part hK hΛ (m := .Z) fun c y hy => by
    rw [← c.I.faceZ_length hy]
    linarith [(c.I.single_sizes (y := y)).2.2.2,c.I.sizes_nonneg y]
  have hχ := S_row hK hΛ (m := .chi) fun c y hy => (c.I.full_sizes hy).1
  have hζ := S_row hK hΛ (m := .zeta) fun c y hy => (c.I.full_sizes hy).2.1
  have hD := S_row hK hΛ (m := .DW) fun c y hy => c.I.gradient_size hy
  have hs := S_row hK hΛ (m := .slope) fun c y hy =>
    (c.I.angular_lapse_sizes hy (c.I.lapse_eight c.cap_p hy)).1
  have hr := S_row hK hΛ (m := .rate) fun c y hy =>
    (c.I.angular_lapse_sizes hy (c.I.lapse_eight c.cap_p hy)).2.trans
      (mul_le_mul (by linarith) (c.I.rays_le y) (c.I.rays_nonneg y) (by linarith))
  have hLC : (fun c : TransferCase K Λ => c.I.norm univ .two .LC) ≲ size :=
    .le_of (fun c => (FaceDirection.norm_gauge univ fun y hy => (c.I.faceC_DL hy).ge).trans_eq
      (c.I.leaf.eval_two _)) (bulk_LC hK hΛ)
  have hLZ : (fun c : TransferCase K Λ => c.I.norm univ .two .LZ) ≲ size :=
    .le_of (fun c => (FaceDirection.norm_gauge univ fun y hy => (c.I.faceZ_DL hy).ge).trans_eq
      (c.I.leaf.eval_two _)) (bulk_LZ hK hΛ)
  exact ((((((hC.add hZ).add hχ).add hζ).add hD).add (hs.add hr))).add (hLC.add hLZ)

/-- The third display on the whole face. -/
theorem third_display : (fun c : TransferCase K Λ => c.I.norm univ .S .aP + c.I.norm univ .S .aV +
    c.I.norm univ .S .Vb + c.I.norm univ .S .Bb + c.I.norm univ .S .d) ≲ size := by
  have hP := S_part hK hΛ (m := .aP) fun c y hy => by
    have n := (c.I.single_sizes (y := y)).1
    linarith [(c.I.lapse_sizes hy).1,n 2,n 3]
  have hV := S_part hK hΛ (m := .aV) fun c y hy => by
    have n := (c.I.single_sizes (y := y)).1
    linarith [(c.I.lapse_sizes hy).2.1,n 4,n 5]
  have hb := S_part hK hΛ (m := .Vb) fun c y hy => by
    have n := c.I.single_sizes (y := y)
    linarith [(c.I.lapse_sizes hy).2.2.2,n.1 4,n.2.1]
  have hB := S_part hK hΛ (m := .Bb) fun c y hy => by
    rw [← c.I.incoming_length hy]
    linarith [(c.I.single_sizes (y := y)).2.1,c.I.sizes_nonneg y]
  exact (((hP.add hV).add hb).add hB).add (S_row hK hΛ fun c y hy => (c.I.full_sizes hy).2.2)

omit hΛ in
/-- The last display on the whole face. -/
theorem last_display : (fun c : TransferCase K Λ => c.I.norm univ .top .p + c.I.norm univ .Q .rate +
    c.I.norm univ .Q .LW) ≲ raySize :=
  (top_row.add (Q_row (zero_le_one.trans hK) fun c _ hy =>
    (c.I.angular_lapse_sizes hy (c.I.lapse_eight c.cap_p hy)).2)).add
      (Q_row (zero_le_one.trans hK) fun c _ hy => c.I.outgoing_rays hy)

end Rows

end TransferCase

/-- `st:first-angular:broad-transfer:main`. The constant M is chosen from K and Λ, before the face,
the cap bounds, the sign and the final time. The estimates hold for the restrictions of the
magnitudes to every subset A of the face, in particular for every Borel representative of a set
that is measurable in the completion of `dt dy`, and all representatives give the same norms by
`FaceDirection.norm_representative`. The bound `normalCap` is not needed, since the signed chart
bound gives `|W| ≤ √K`. -/
theorem broad_transfer (K Λ : ℝ) (hK : 1 ≤ K) (hΛ : 1 ≤ Λ) : ∃ M : ℝ, 1 ≤ M ∧
    ∀ {s h η : ℝ} (I : FaceDirection K Λ s h η),
      I.capNorm ⊤ .p + (I.capNorm 2 .C + I.capNorm 2 .Z) ≤ ENNReal.ofReal (K*η) →
      ∀ A : Set Base,
        I.norm A .top .W ≤ ENNReal.ofReal (2*K) ∧
        I.norm A .S .C + I.norm A .S .Z + I.norm A .S .chi + I.norm A .S .zeta + I.norm A .S .DW +
          (I.norm A .S .slope + I.norm A .S .rate) + (I.norm A .two .LC + I.norm A .two .LZ) ≤
            ENNReal.ofReal (M*η) ∧
        I.norm A .S .aP + I.norm A .S .aV + I.norm A .S .Vb + I.norm A .S .Bb + I.norm A .S .d ≤
          ENNReal.ofReal (M*η) ∧
        I.norm A .top .p + I.norm A .Q .rate + I.norm A .Q .LW ≤ ENNReal.ofReal (M*(η+h)) ∧
        ∀ C₀ : ℝ, 0 ≤ C₀ → I.raySum ≤ ENNReal.ofReal (C₀*η) →
          I.norm A .top .p + I.norm A .Q .rate + I.norm A .Q .LW ≤
            ENNReal.ofReal (M*(η+C₀*η)) := by
  obtain ⟨c₂,h₂⟩ := TransferCase.second_display hK hΛ
  obtain ⟨c₃,h₃⟩ := TransferCase.third_display hK hΛ
  obtain ⟨c₄,h₄⟩ := TransferCase.last_display (Λ := Λ) hK
  have p₂ : (0:ℝ) ≤ c₂ := c₂.coe_nonneg
  have p₃ : (0:ℝ) ≤ c₃ := c₃.coe_nonneg
  have p₄ : (0:ℝ) ≤ c₄ := c₄.coe_nonneg
  refine ⟨1+c₂+c₃+c₄,by linarith,fun {s h η} I hc A => ?_⟩
  have hη := I.slab.range.1
  have r (N : ChartNorm) (m : TurnLength) : I.norm A N m ≤ I.norm univ N m := I.norm_restrict A N
  have up {x : ℝ≥0∞} {c : ℝ≥0} {a : ℝ} (hx : x ≤ c*ENNReal.ofReal a) (ha : 0 ≤ a)
      (hc : (c:ℝ) ≤ 1+c₂+c₃+c₄) : x ≤ ENNReal.ofReal ((1+c₂+c₃+c₄)*a) := by
    refine hx.trans ?_
    rw [← ENNReal.ofReal_coe_nnreal,← ENNReal.ofReal_mul c.coe_nonneg]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hc ha)
  have last {e : ℝ} (he : 0 ≤ e) (hr : I.raySum ≤ ENNReal.ofReal e) :
      I.norm A .top .p + I.norm A .Q .rate + I.norm A .Q .LW ≤
        ENNReal.ofReal ((1+c₂+c₃+c₄)*(η+e)) :=
    up ((add_le_add (add_le_add (r _ _) (r _ _)) (r _ _)).trans (h₄ ⟨s,h,η,e,I,hc,he,hr⟩))
      (add_nonneg hη he) (by linarith)
  let c : TransferCase K Λ := ⟨s,h,η,h,I,hc,I.small.1,I.raySum_le⟩
  have e₂ := h₂ c
  have e₃ := h₃ c
  dsimp only at e₂ e₃
  refine ⟨?_,?_,?_,last I.small.1 I.raySum_le,fun C₀ hC hr => last (mul_nonneg hC hη) hr⟩
  · refine (FaceDirection.norm_gauge A fun y hy => (I.W_size hy).trans
      (by linarith [I.one_le] : K ≤ 2*K)).trans ?_
    exact essSup_le_of_ae_le _ (.of_forall fun _ => le_rfl)
  · refine up (le_trans ?_ e₂) hη (by linarith)
    gcongr <;> exact r _ _
  · refine up (le_trans ?_ e₃) hη (by linarith)
    gcongr <;> exact r _ _

end Curvature.Optical.FixedFace
