import Curvature.Restart.Completed.Spaces.Graph
import Curvature.Restart.Completed.Spaces.Slice

/-!
# Coordinate and geometric norms on one leaf

The first two claims of `st:restart:completed-wave:spaces` for a fixed smooth metric. The
Hessian of a class is taken in the sense of distributions, `∇²v = D_xp - Γp` with `p = dv`.
A pair with geometric regularity has `D_xp` locally square integrable, so the bounds of `Slice`
apply. All constants are explicit.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology Distributions
noncomputable section

namespace Curvature.Restart.Completed

open Chart (Form christoffel)
open Sobolev Sobolev.Homogeneous
open Background (weakHessian)

variable {G : Domain 3 → Form (Domain 3)} {Λ L : ℝ} {η : Ioc (0:ℝ) 1}

/-- The differential of a class in `Ḣ¹`. -/
def differential (v : HomOne) (x : Domain 3) : Domain 3 →L[ℝ] ℂ := cov (v.gradient x)

/-- The Hessian on the leaf of the position of an element of `E_*`. -/
def leafHessian (G : Domain 3 → Form (Domain 3)) (u : Graph η) :
    Domain 3 → Domain 3 →L[ℝ] Domain 3 →L[ℝ] ℂ :=
  covariant G (differential (Graph.position u)) fun x => cov₂ (Graph.hessian u x)

/-- The size `Z₀ = ‖dv‖_{L²(dμ)}` with geometric length. -/
def sizeZ (G : Domain 3 → Form (Domain 3)) (v : HomOne) : ℝ≥0∞ :=
  eLpNorm (fun x => length (G x) (differential v x)) 2 (leafVolume G)

/-- The size `D₁ = ‖dv‖_{L²(dμ)} + ‖w‖_{L²(dμ)}`. -/
def sizeOne (G : Domain 3 → Form (Domain 3)) (u : Energy) : ℝ≥0∞ :=
  sizeZ G u.fst + eLpNorm u.snd 2 (leafVolume G)

/-- The size `D₂ = ‖∇²v‖_{L²(dμ)} + ‖dw‖_{L²(dμ)}`. -/
def sizeTwo (G : Domain 3 → Form (Domain 3)) (u : Graph η) : ℝ≥0∞ :=
  eLpNorm (fun x => length₂ (G x) (leafHessian G u x)) 2 (leafVolume G) +
    sizeZ G (Graph.velocity u)

/-- The constant `C_Λ = 10(1 + 4/√3)Λ⁴`. -/
def graphConstant (Λ : ℝ) : ℝ := 10 * (1 + 4 / √3) * Λ ^ 4

theorem norm_gradient_eq (v : HomOne) :
    ENNReal.ofReal ‖v.gradient‖ = eLpNorm (fun x => arr (differential v x)) 2 volume := by
  simp only [differential,arr_cov]
  rw [Lp.norm_def,ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]

theorem norm_hessian_eq (H : Hessians) :
    ENNReal.ofReal ‖H‖ = eLpNorm (fun x => arr₂ (cov₂ (H x))) 2 volume := by
  simp only [arr₂_cov]
  rw [Lp.norm_def,ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]

theorem differential_mem (v : HomOne) : MemLp (fun x => arr (differential v x)) 2 volume := by
  simp only [differential,arr_cov]
  exact Lp.memLp _

theorem second_mem (H : Hessians) : MemLp (fun x => arr₂ (cov₂ (H x))) 2 volume := by
  simp only [arr₂_cov]
  exact Lp.memLp _

/-- A covector field with square integrable array. -/
theorem memLp_of_arr {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {p : ℝ≥0∞}
    {U : Domain 3 → Domain 3 →L[ℝ] F} (h : MemLp (fun x => arr (U x)) p volume) :
    MemLp U p volume := by
  have hm : AEStronglyMeasurable U volume := (cov.continuous.comp_aestronglyMeasurable h.1).congr
    (.of_forall fun x => cov_arr (U x))
  exact h.of_le hm (.of_forall fun x => norm_le_arr (U x))

theorem memLp_of_arr₂ {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {p : ℝ≥0∞}
    {A : Domain 3 → Domain 3 →L[ℝ] Domain 3 →L[ℝ] F}
    (h : MemLp (fun x => arr₂ (A x)) p volume) : MemLp A p volume := by
  have hc : Continuous (cov₂ (d := 3) (F := F)) := cov₂.continuous
  have hm : AEStronglyMeasurable A volume := (hc.comp_aestronglyMeasurable h.1).congr
    (.of_forall fun x => cov₂_arr (A x))
  have hb (x : Domain 3) : ‖A x‖ ≤ ‖arr₂ (A x)‖ := norm_le_arr₂ (A x)
  refine MemLp.of_le (f := A) h hm ?_
  exact .of_forall hb

theorem localSquare_of_memLp {E : Type*} [NormedAddCommGroup E] {f : Domain 3 → E}
    (h : MemLp f 2 volume) : LocalSquare ⊤ f := fun _ _ _ => h.restrict _

/-- The weak derivatives of a covector field may be checked on the entries. -/
theorem localH1_of_entries {p : Domain 3 → Domain 3 →L[ℝ] ℂ}
    {P : Domain 3 → Domain 3 →L[ℝ] Domain 3 →L[ℝ] ℂ} (hp : LocalSquare ⊤ p)
    (hP : LocalSquare ⊤ P) (h : ∀ i j, HasWeakDeriv volume ⊤ [axis i] (fun x => p x (axis j))
      fun x => P x (axis i) (axis j)) : LocalH1 ⊤ p P := by
  refine localH1_entries.mpr fun j => ⟨localSquare_apply hp (axis j),?_,fun i => h i j⟩
  exact localSquare_of_apply fun i => localSquare_apply (localSquare_apply hP (axis i)) (axis j)

/-- The differential of the position is in `H¹` with derivative `D²v`. -/
theorem graph_localH1 (u : Graph η) : LocalH1 ⊤ (differential (Graph.position u))
    fun x => cov₂ (Graph.hessian u x) := by
  refine localH1_of_entries (localSquare_of_memLp (memLp_of_arr (differential_mem _)))
    (localSquare_of_memLp (memLp_of_arr₂ (second_mem _))) fun i j => ?_
  simp only [differential,cov₂_axis,cov_axis]
  exact Graph.isHessian u i j

section Bounds

variable (hG : SliceMetric G Λ L)
include hG

theorem size_differential (v : HomOne) :
    sizeZ G v ≤ ENNReal.ofReal (Λ ^ (5/4:ℝ)) * ENNReal.ofReal ‖v.gradient‖ ∧
      ENNReal.ofReal ‖v.gradient‖ ≤ ENNReal.ofReal (Λ ^ (5/4:ℝ)) * sizeZ G v := by
  have h := eLpNorm_length hG.elliptic (p := 2) (by norm_num) (differential v)
  have he : (1/2:ℝ) + 3 / (2 * (2:ℝ≥0∞).toReal) = 5/4 := by norm_num
  rwa [he,← norm_gradient_eq] at h

/-- The norms on `E₀` are equivalent with factor `Λ^{5/4}`. -/
theorem energy_equivalence (u : Energy) :
    sizeOne G u ≤ ENNReal.ofReal (Λ ^ (5/4:ℝ)) * ENNReal.ofReal ‖u‖ ∧
      ENNReal.ofReal ‖u‖ ≤ ENNReal.ofReal (Λ ^ (5/4:ℝ)) * sizeOne G u := by
  have hv := size_differential hG u.fst
  have he : (3:ℝ) / (2 * (2:ℝ≥0∞).toReal) = 3/4 := by norm_num
  have hn : ENNReal.ofReal ‖u.snd‖ = eLpNorm u.snd 2 volume := by
    rw [Lp.norm_def,ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
  have h₁ := eLpNorm_leaf_le hG.elliptic (p := 2) (by norm_num) u.snd
  have h₂ := eLpNorm_le_leaf hG.elliptic (p := 2) (by norm_num) u.snd
  rw [he] at h₁ h₂
  have hm := power_mono (hG.elliptic 0).one_le (show (3/4:ℝ) ≤ 5/4 by norm_num)
  rw [energy_norm,ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _),hn,sizeOne,mul_add,mul_add]
  exact ⟨add_le_add hv.1 (h₁.trans (mul_le_mul_left hm _)),
    add_le_add hv.2 (h₂.trans (mul_le_mul_left hm _))⟩

/-- Both explicit factors are at most `C_Λ(1+L)`. -/
theorem constant_bounds : Λ ^ (5/4:ℝ) ≤ graphConstant Λ * (1 + L) ∧
    Λ ^ (7/4:ℝ) * (1 + 3 * Λ * L * S₃ / 2) ≤ graphConstant Λ * (1 + L) := by
  have h₁ := (hG.elliptic 0).one_le
  have hΛ := hG.pos
  have hL := hG.nonneg
  have hS := S₃_pos
  have e (s : ℝ) (n : ℕ) (h : s ≤ n) : Λ ^ s ≤ Λ ^ n := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le h₁ h
  have hc : graphConstant Λ = 10 * (1 + S₃) * Λ ^ 4 := rfl
  have h₃ : Λ ^ 3 ≤ Λ ^ 4 := pow_le_pow_right₀ h₁ (by norm_num)
  have hp := pow_pos hΛ 3
  rw [hc]
  constructor
  · refine (e (5/4) 4 (by norm_num)).trans ?_
    nlinarith [mul_nonneg hS.le hL,mul_nonneg (pow_pos hΛ 4).le (mul_nonneg hS.le hL),
      mul_nonneg (pow_pos hΛ 4).le hS.le,mul_nonneg (pow_pos hΛ 4).le hL]
  · refine (mul_le_mul_of_nonneg_right (e (7/4) 2 (by norm_num)) (by positivity)).trans ?_
    have h₄ : Λ ^ 2 * (1 + 3 * Λ * L * S₃ / 2) ≤ Λ ^ 3 * (1 + 3 * L * S₃ / 2) := by
      have : Λ ^ 2 ≤ Λ ^ 3 := pow_le_pow_right₀ h₁ (by norm_num)
      nlinarith [mul_nonneg hS.le hL]
    refine h₄.trans ((mul_le_mul_of_nonneg_right h₃ (by positivity)).trans ?_)
    have h₅ : 1 + 3 * L * S₃ / 2 ≤ 10 * (1 + S₃) * (1 + L) := by nlinarith [mul_nonneg hS.le hL]
    calc Λ ^ 4 * (1 + 3 * L * S₃ / 2) ≤ Λ ^ 4 * (10 * (1 + S₃) * (1 + L)) :=
          mul_le_mul_of_nonneg_left h₅ (pow_pos hΛ 4).le
      _ = _ := by ring

/-- The Hessian on the leaf and the coordinate array. -/
theorem size_hessian (u : Graph η) :
    eLpNorm (fun x => length₂ (G x) (leafHessian G u x)) 2 (leafVolume G) ≤
        ENNReal.ofReal (Λ ^ (7/4:ℝ) * (1 + 3 * Λ * L * S₃ / 2)) *
          ENNReal.ofReal ‖Graph.hessian u‖ ∧
      ENNReal.ofReal ‖Graph.hessian u‖ ≤
        ENNReal.ofReal (Λ ^ (7/4:ℝ) * (1 + 3 * Λ * L * S₃ / 2)) *
          eLpNorm (fun x => length₂ (G x) (leafHessian G u x)) 2 (leafVolume G) := by
  have hΛ := hG.pos
  have hu := graph_localH1 u
  have hp := differential_mem (Graph.position u)
  have hP := second_mem (Graph.hessian u)
  have h := (eLpNorm_length₂ hG.elliptic (p := 2) (by norm_num) (leafHessian G u)).1
  have he : (1:ℝ) + 3 / (2 * (2:ℝ≥0∞).toReal) = 7/4 := by norm_num
  rw [he] at h
  have hf := h.trans (mul_le_mul_right (hG.hessian_forward hu hp hP) _)
  rw [← mul_assoc,← ENNReal.ofReal_mul (Real.rpow_nonneg hΛ.le _),← norm_hessian_eq] at hf
  refine ⟨hf,?_⟩
  rw [norm_hessian_eq]
  exact hG.hessian_backward hu hp (hf.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    ENNReal.ofReal_lt_top))

omit hG in
theorem weighted_sum {a b c a' b' c' k e : ℝ≥0∞} (ha : a ≤ k * a') (hb : b ≤ k * b')
    (hc : c ≤ k * c') : a + b + e * c ≤ k * (a' + b' + e * c') := by
  rw [mul_add,mul_add,mul_left_comm]
  exact add_le_add (add_le_add ha hb) (mul_le_mul_right hc e)

omit hG in
theorem graph_enorm (u : Graph η) : ENNReal.ofReal ‖u‖ = ENNReal.ofReal ‖Graph.hessian u‖ +
    ENNReal.ofReal ‖(Graph.velocity u).gradient‖ +
      ENNReal.ofReal η * ENNReal.ofReal ‖(Graph.position u).gradient‖ := by
  have hη : (0:ℝ) ≤ η := η.2.1.le
  rw [Graph.norm_eq,ENNReal.ofReal_add (add_nonneg (norm_nonneg _) (norm_nonneg _))
    (mul_nonneg hη (norm_nonneg _)),ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _),
    ENNReal.ofReal_mul hη]

/-- The geometric norm `D₂ + ηZ₀` and the coordinate norm of `E_*` are equivalent with factor
`C_Λ(1+L)`. -/
theorem graph_equivalence (u : Graph η) :
    sizeTwo G u + ENNReal.ofReal η * sizeZ G (Graph.position u) ≤
        ENNReal.ofReal (graphConstant Λ * (1 + L)) * ENNReal.ofReal ‖u‖ ∧
      ENNReal.ofReal ‖u‖ ≤ ENNReal.ofReal (graphConstant Λ * (1 + L)) *
        (sizeTwo G u + ENNReal.ofReal η * sizeZ G (Graph.position u)) := by
  obtain ⟨c₁,c₂⟩ := constant_bounds hG
  replace c₁ := ENNReal.ofReal_le_ofReal c₁
  replace c₂ := ENNReal.ofReal_le_ofReal c₂
  obtain ⟨p₁,p₂⟩ := size_differential hG (Graph.position u)
  obtain ⟨w₁,w₂⟩ := size_differential hG (Graph.velocity u)
  obtain ⟨h₁,h₂⟩ := size_hessian hG u
  rw [graph_enorm,sizeTwo]
  exact ⟨weighted_sum (h₁.trans (mul_le_mul_left c₂ _)) (w₁.trans (mul_le_mul_left c₁ _))
      (p₁.trans (mul_le_mul_left c₁ _)),
    weighted_sum (h₂.trans (mul_le_mul_left c₂ _)) (w₂.trans (mul_le_mul_left c₁ _))
      (p₂.trans (mul_le_mul_left c₁ _))⟩

end Bounds

end Curvature.Restart.Completed
