import Curvature.Optical.InitialCap.Bridge

/-!
# Pointwise angular defects of the physical normal

For Lemma `st:fd062-3:cap-defects`. The errors of the selected graph lemma control the defects of
the normal and of its two angular derivatives, the logarithm of the lapse, the projected round
Hessian and the Gram defect at one point.
-/

open Filter MeasureTheory Metric Set Matrix Manifold
open scoped ENNReal Real ContDiff Topology Manifold RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Optical.InitialCap

open Initial
open Angular (Sphere planeAt)
open Parabolic.Graph (Field Ambient Plane)
open RicciCoordinates (Mat form field)
open CapArea (frame)
open ShellPointwise (errors ddN ddN_nonneg)
open SelectedCartesian (da dN)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

/-- The round length of the angular differential of the logarithm of the lapse. -/
def Slice.logLength (C : Slice) (w : Sphere) (x : Ambient) : ℝ :=
  √(∑ i, (delta (fun z y => Real.log (C.b z y)) w x (frame w i)) ^ 2)

section Pointwise
variable (C : Slice) (r : Bounds.Regular C.g C.u) (w : Sphere) (x : Ambient)

/-- The summands of the error of the selected graph. -/
theorem errors_split {δ : ℝ} (h : errors r w x ≤ δ) :
    |C.b w x - 1| + ‖da r w x‖ ≤ δ ∧
    ‖normalError C r w x‖ + ‖dN r w x‖ + ddN r w x ≤ δ ∧
    ‖normalError C r w x‖ ≤ δ ∧ ‖dN r w x‖ ≤ δ ∧ ddN r w x ≤ δ ∧ 0 ≤ δ := by
  have h₀ : |C.b w x - 1| + ‖da r w x‖ + ‖normalError C r w x‖ + ‖dN r w x‖ + ddN r w x ≤ δ := h
  have h₁ := abs_nonneg (C.b w x - 1)
  have h₂ := norm_nonneg (da r w x)
  have h₃ := norm_nonneg (normalError C r w x)
  have h₄ := norm_nonneg (dN r w x)
  have h₅ := ddN_nonneg r w x
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith

theorem unit_combination {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ι → ℝ) (T : ι → E) (hc : ∑ i, c i ^ 2 ≤ 1) :
    ‖∑ i, c i • T i‖ ≤ √(∑ i, ‖T i‖ ^ 2) := by
  refine (norm_sum_le _ _).trans ?_
  have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => |c i|) (fun i => ‖T i‖)
  simp only [sq_abs] at h
  refine (Finset.sum_congr rfl fun i _ => by rw [norm_smul,Real.norm_eq_abs]).trans_le (h.trans ?_)
  exact mul_le_of_le_one_left (Real.sqrt_nonneg _) (Real.sqrt_le_one.mpr hc)

/-- The defect of the first angular derivative on a unit vector. -/
theorem first_le (e : planeAt w) (he : ‖e‖ = 1) : ‖C.W w x e + e.val‖ ≤ ‖dN r w x‖ := by
  rw [first_defect C r,norm_neg]
  let T (i : Fin 2) : Ambient := AngularChain.d (fun z => normalError C r z x) w (frame w i)
  have hs : AngularChain.d (fun z => normalError C r z x) w e = ∑ i, ⟪frame w i,e⟫ • T i := by
    have hb := congrArg (fun q : planeAt w => q.val) ((frame w).sum_repr e)
    simp only [OrthonormalBasis.repr_apply_apply,Submodule.coe_sum,Submodule.coe_smul] at hb
    conv_lhs => rw [AngularChain.d,← hb,map_sum]
    exact Finset.sum_congr rfl fun i _ => map_smul _ _ _
  have hc : ∑ i, ⟪frame w i,e⟫ ^ 2 ≤ 1 := by
    have h := (frame w).sum_sq_norm_inner_right e
    simp only [Real.norm_eq_abs,sq_abs] at h
    rw [h,he,one_pow]
  have hn : ‖dN r w x‖ = √(∑ i, ‖T i‖ ^ 2) := by
    rw [EuclideanSpace.norm_eq,Fintype.sum_prod_type]
    refine congrArg Real.sqrt (Finset.sum_congr rfl fun i _ => ?_)
    rw [EuclideanSpace.norm_sq_eq]
    rfl
  rw [hs,hn]
  exact unit_combination _ _ hc

/-- The defect of the round Hessian on two unit vectors. -/
theorem second_le (e f : planeAt w) (he : ‖e‖ = 1) (hf : ‖f‖ = 1) :
    ‖C.normalHessian w x e f - ⟪e,f⟫ • w.val‖ ≤ ddN r w x := by
  rw [second_defect C r,norm_neg]
  have hu := Bounds.unit_le (frame w) (Bounds.jets (fun z => normalError C r z x) 2 w)
    ⟨![e,f],fun i => by fin_cases i; exacts [he,hf]⟩
  rwa [ShellPointwise.value_H (error_smooth C r x w)] at hu

/-- The logarithm of the lapse and its round differential. -/
theorem log_le {δ : ℝ} (h : errors r w x ≤ δ) (hd : δ ≤ 1/4) :
    |Real.log (C.b w x)| + C.logLength w x ≤ 2*δ := by
  obtain ⟨h₁,_⟩ := errors_split C r w x h
  have hb := abs_le.mp ((le_add_of_nonneg_right (norm_nonneg (da r w x))).trans h₁)
  have hp : 3/4 ≤ C.b w x := by linarith
  have hp' : 0 < C.b w x := by linarith
  have hi : (C.b w x)⁻¹ ≤ 4/3 := by
    rw [inv_le_comm₀ hp' (by norm_num)]
    linarith
  have hl : |Real.log (C.b w x)| ≤ 4/3 * |C.b w x - 1| := by
    have hu := Real.log_le_sub_one_of_pos hp'
    have hv := Real.one_sub_inv_le_log_of_pos hp'
    rw [abs_le]
    have ha := le_abs_self (C.b w x - 1)
    have ha' := neg_abs_le (C.b w x - 1)
    have hq : 1 - (C.b w x)⁻¹ = (C.b w x)⁻¹ * (C.b w x - 1) := by field_simp
    have hz : |(C.b w x)⁻¹ * (C.b w x - 1)| ≤ 4/3 * |C.b w x - 1| := by
      rw [abs_mul,abs_of_pos (inv_pos.mpr hp')]
      exact mul_le_mul_of_nonneg_right hi (abs_nonneg _)
    constructor
    · rw [hq] at hv
      linarith [(abs_le.mp hz).1]
    · linarith [abs_nonneg (C.b w x - 1)]
  have he (i : Fin 2) : delta (fun z y => Real.log (C.b z y)) w x (frame w i) =
      (C.b w x)⁻¹ * da r w x i := by
    have hs := AngularChain.first_at (A := Real.log) (z := fun z => C.b z x)
      (Real.contDiffAt_log.mpr hp'.ne') (SelectedCartesian.angular_a r x w) (frame w i)
    refine hs.trans ?_
    rw [(Real.hasDerivAt_log hp'.ne').hasFDerivAt.fderiv]
    exact mul_comm _ _
  have hn : C.logLength w x = (C.b w x)⁻¹ * ‖da r w x‖ := by
    rw [Slice.logLength,EuclideanSpace.norm_eq]
    simp_rw [he,mul_pow,← Finset.mul_sum,Real.norm_eq_abs,sq_abs]
    rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (inv_nonneg.mpr hp'.le)]
  rw [hn]
  have hm := mul_le_mul_of_nonneg_right hi (norm_nonneg (da r w x))
  have h₀ := (add_nonneg (abs_nonneg _) (norm_nonneg _)).trans h₁
  linarith

/-- A sum of four squares of entries. -/
theorem four_le {T : Fin 2 → Fin 2 → ℝ} {M : ℝ} (hM : 0 ≤ M) (h : ∀ i j, |T i j| ≤ M) :
    √(∑ i, ∑ j, T i j ^ 2) ≤ 2*M := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    (sq_abs (T i j)).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) (h i j) 2)).trans_eq ?_
  simp
  ring

/-- The projected round Hessian. -/
theorem angular_le (hc : EntireGraph.Comparable (C.g x)) {δ : ℝ} (h : errors r w x ≤ δ) :
    C.angularLength w x ≤ 4*δ := by
  obtain ⟨_,h₂,_,_,_,h₀⟩ := errors_split C r w x h
  have hx := r.regular x w
  have hm : x ∈ (C.phys w).Ω := hx
  have hu : (C.phys w).dot x (C.N w x) (C.N w x) = 1 := by
    rw [bridge_N C r,map_neg,map_neg,_root_.neg_apply,neg_neg]
    exact (r.phase w).unit (mem_univ x)
  have hs (a b : Ambient) : (C.phys w).dot x a b = (C.phys w).dot x b a :=
    (C.phys w).symmetric hm a b
  have hN : C.proj w x (C.N w x) = 0 := by
    change C.N w x - (C.phys w).dot x (C.N w x) (C.N w x) • C.N w x = 0
    rw [hu,one_smul,sub_self]
  -- the projection does not increase the metric length
  have hp (v : Ambient) : (C.phys w).length x (C.proj w x v) ≤ √2 * ‖v‖ := by
    have hq : form (C.g x) (C.proj w x v) (C.proj w x v) ≤ form (C.g x) v v := by
      change (C.phys w).dot x (v - (C.phys w).dot x (C.N w x) v • C.N w x)
        (v - (C.phys w).dot x (C.N w x) v • C.N w x) ≤ (C.phys w).dot x v v
      simp only [map_sub,map_smul,_root_.sub_apply,_root_.smul_apply,smul_eq_mul,hu,
        hs v (C.N w x)]
      nlinarith [sq_nonneg ((C.phys w).dot x (C.N w x) v)]
    rw [Double.Metric.length,Continuity.length,← Real.sqrt_sq (norm_nonneg v),
      ← Real.sqrt_mul (by norm_num)]
    exact Real.sqrt_le_sqrt (hq.trans (hc v).2)
  have he (i j : Fin 2) :
      |(C.phys w).length x (C.angularDefect w x (frame w i) (frame w j))| ≤ 2*δ := by
    rw [abs_of_nonneg (show 0 ≤ (C.phys w).length x _ from Real.sqrt_nonneg _)]
    set e := frame w i
    set f := frame w j
    have hd := second_le C r w x e f ((frame w).norm_eq_one i) ((frame w).norm_eq_one j)
    have hz : C.angularDefect w x e f = C.proj w x
        ((C.normalHessian w x e f - ⟪e,f⟫ • w.val) + ⟪e,f⟫ • (C.N w x + w.val)) := by
      rw [Slice.angularDefect,smul_add,map_add,map_sub,map_add,map_smul (C.proj w x) _ (C.N w x),
        hN,smul_zero,zero_add,sub_add_cancel]
    have hi : |⟪e,f⟫| ≤ 1 := (abs_real_inner_le_norm e f).trans_eq (by
      rw [(frame w).norm_eq_one i,(frame w).norm_eq_one j,one_mul])
    have hv : ‖(C.normalHessian w x e f - ⟪e,f⟫ • w.val) + ⟪e,f⟫ • (C.N w x + w.val)‖ ≤ δ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul,Real.norm_eq_abs,normal_defect C r,norm_neg]
      have hk := mul_le_of_le_one_left (norm_nonneg (normalError C r w x)) hi
      linarith [norm_nonneg (dN r w x)]
    rw [hz]
    refine (hp _).trans ((mul_le_mul_of_nonneg_left hv (Real.sqrt_nonneg _)).trans ?_)
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩) h₀
  exact (four_le (by positivity) he).trans_eq (by ring)

theorem form_near (G : Mat 3) (a b : Ambient) :
    |form G a b - ⟪a,b⟫| ≤ ‖G - 1‖ * ‖a‖ * ‖b‖ := by
  rw [← Parabolic.Graph.form_one a b,← Parabolic.Graph.form_sub]
  refine (Parabolic.Graph.form_bound _ a b).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_right (opNorm_le_frobenius _) (by positivity)

/-- The Gram defect. -/
theorem gram_le {δ ε : ℝ} (h : errors r w x ≤ δ) (hd : δ ≤ 1/4) (hg : ‖C.g x - 1‖ ≤ ε) :
    C.gramLength w x ≤ 4*ε + 5*δ := by
  obtain ⟨_,_,_,h₂,_,h₀⟩ := errors_split C r w x h
  have hε := (norm_nonneg _).trans hg
  have he (i j : Fin 2) :
      |C.gramDefect w x (frame w i) (frame w j)| ≤ 2*ε + 5/2*δ := by
    set e := frame w i
    set f := frame w j
    have he' : ‖e.val‖ = 1 := (frame w).norm_eq_one i
    have hf' : ‖f.val‖ = 1 := (frame w).norm_eq_one j
    have h₃ := (first_le C r w x e ((frame w).norm_eq_one i)).trans h₂
    have h₄ := (first_le C r w x f ((frame w).norm_eq_one j)).trans h₂
    have ha (z : planeAt w) (hz : ‖z.val‖ = 1) (hw : ‖C.W w x z + z.val‖ ≤ δ) :
        ‖C.W w x z‖ ≤ 5/4 := by
      have := norm_sub_le (C.W w x z + z.val) z.val
      rw [add_sub_cancel_right,hz] at this
      linarith
    have hi : C.gramDefect w x e f = (form (C.g x) (C.W w x e) (C.W w x f) -
        ⟪C.W w x e,C.W w x f⟫) + (⟪C.W w x e + e.val,C.W w x f⟫ -
          ⟪e.val,C.W w x f + f.val⟫) := by
      rw [Slice.gramDefect,inner_add_left,inner_add_right]
      change form (C.g x) _ _ - ⟪e.val,f.val⟫ = _
      ring
    have h₅ := form_near (C.g x) (C.W w x e) (C.W w x f)
    have h₆ := abs_real_inner_le_norm (C.W w x e + e.val) (C.W w x f)
    have h₇ := abs_real_inner_le_norm e.val (C.W w x f + f.val)
    have h₈ := ha e he' h₃
    have h₉ := ha f hf' h₄
    rw [hi]
    refine (abs_add_le _ _).trans ((add_le_add h₅ (abs_sub _ _)).trans ?_)
    have m₁ : ‖C.g x - 1‖ * ‖C.W w x e‖ * ‖C.W w x f‖ ≤ ε * (5/4) * (5/4) :=
      mul_le_mul (mul_le_mul hg h₈ (norm_nonneg _) hε) h₉ (norm_nonneg _) (by positivity)
    have m₂ : ‖C.W w x e + e.val‖ * ‖C.W w x f‖ ≤ δ * (5/4) :=
      mul_le_mul h₃ h₉ (norm_nonneg _) h₀
    rw [he',one_mul] at h₇
    linarith
  exact (four_le (by positivity) he).trans_eq (by ring)

theorem lapse_eq : C.lapseLength w x = ShellPointwise.dPa r w x := by
  rw [Slice.lapseLength,bridge_proj C r]
  rfl

end Pointwise

end Curvature.Optical.InitialCap
