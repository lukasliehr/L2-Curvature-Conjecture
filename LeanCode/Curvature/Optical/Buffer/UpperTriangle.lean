import Curvature.Optical.Buffer.Frame
import Curvature.Optical.PhaseSlab.MetricRule
import Curvature.Optical.PhaseSlab.Norms

/-!
# The strict upper triangle of the connection coefficients

For `st:fm093-2:prepared-buffer` (3). The entries `(A_μ)_{ij} = g(𝐃_{e_μ}e_j,e_i)` with `i < j`
determine the full array, since the connection is compatible with the metric and the frame is
orthonormal. The full arrays and their slice gradients have `√2` times the length of the strict
triangle. The derivatives in the four frame directions dominate the slice gradient.
-/

open Set Module Manifold IsManifold MeasureTheory
open scoped ContDiff Manifold Topology ENNReal
noncomputable section

namespace Curvature.Optical.Buffer

open Angular (Space)
open AngularGeometry AngularGeometry.NormalSlab
open PhaseSlab (sliceVolume)

/-- The index pairs `i < j` in `{0,1,2,3}`. -/
abbrev Upper := {q : Fin 4 × Fin 4 // q.1 < q.2}

/-- A symmetric array which vanishes on the diagonal has twice the sum of its strict triangle. -/
theorem sum_upper {s : Fin 4 → Fin 4 → ℝ} (hs : ∀ i j, s i j = s j i) (h0 : ∀ i, s i i = 0) :
    ∑ I : Fin 4 × Fin 4, s I.1 I.2 = 2 * ∑ I : Upper, s I.1.2 I.1.1 := by
  have h : ∑ I : Upper, s I.1.2 I.1.1 =
      ∑ I : Fin 4 × Fin 4, if I.1 < I.2 then s I.2 I.1 else 0 := by
    rw [← Finset.sum_filter]
    exact (Finset.sum_subtype _ (fun _ => by simp) fun I : Fin 4 × Fin 4 => s I.2 I.1).symm
  rw [h,Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp only [Fin.sum_univ_four,h0]
  simp only [show ∀ i j : Fin 4, (if i < j then s j i else 0) = if i < j then s i j else 0 from
    fun i j => by rw [hs]]
  simp only [Fin.isValue,lt_self_iff_false,if_false,show (0:Fin 4) < 1 by decide,
    show (0:Fin 4) < 2 by decide,show (0:Fin 4) < 3 by decide,show (1:Fin 4) < 2 by decide,
    show (1:Fin 4) < 3 by decide,show (2:Fin 4) < 3 by decide,show ¬(1:Fin 4) < 0 by decide,
    show ¬(2:Fin 4) < 0 by decide,show ¬(3:Fin 4) < 0 by decide,show ¬(2:Fin 4) < 1 by decide,
    show ¬(3:Fin 4) < 1 by decide,show ¬(3:Fin 4) < 2 by decide,if_true]
  rw [hs 1 0,hs 2 0,hs 3 0,hs 2 1,hs 3 1,hs 3 2]
  ring

namespace SliceFrame

variable {J : Time.Domain} {M : Type*} [TopologicalSpace M] [ChartedSpace Space M]
    {D : NormalSlab J Space M} (F : SliceFrame D) {p : ℝ × M}

/-- The signs of the frame, `g(e₀,e₀) = -1` and `g(e_i,e_i) = 1`. -/
def sign (β : Fin 4) : ℝ := if β = 0 then -1 else 1

/-- The spacetime frame is orthonormal on the slab. -/
theorem vec_pair (hp : p.1 ∈ J.carrier) (β γ : Fin 4) :
    D.metric p (F.vec β p) (F.vec γ p) = if β = γ then sign β else 0 := by
  have hn := (D.positive p.1 hp p.2).ne'
  refine Fin.cases ?_ (fun i => ?_) β <;> refine Fin.cases ?_ (fun j => ?_) γ
  · rw [vec_zero,PhaseSlab.T_pair D hp,if_pos rfl,sign,if_pos rfl]
    exact congrArg Neg.neg (mul_inv_cancel₀ hn)
  · rw [vec_zero,PhaseSlab.T_pair D hp,vec_succ,if_neg (Fin.succ_ne_zero j).symm]
    change -(D.n p * 0) = 0
    rw [mul_zero,neg_zero]
  · rw [vec_zero,vec_succ,PhaseSlab.metric_slice,if_neg (Fin.succ_ne_zero i)]
    change -(D.n p)^2 * 0 * _ + D.slice p (F.E i p) 0 = 0
    rw [map_zero,mul_zero,zero_mul,add_zero]
  · rw [vec_succ,vec_succ,PhaseSlab.metric_slice]
    change -(D.n p)^2 * 0 * 0 + D.slice p (F.E i p) (F.E j p) = _
    rw [F.ortho p hp,mul_zero,zero_add]
    by_cases h : i = j
    · rw [if_pos h,if_pos (congrArg Fin.succ h),sign,if_neg (Fin.succ_ne_zero i)]
    · rw [if_neg h,if_neg fun e => h (Fin.succ_injective _ e)]

/-- The entries `(A_μ)_{ij} = g(𝐃_{e_μ}e_j,e_i)` with `i < j` and `1 ≤ μ ≤ 3`. -/
def upper (I : Fin 3 × Upper) : ℝ × M → ℝ := F.conn I.1.succ I.2.1.2 I.2.1.1

/-- The entries `(A₀)_{ij} = g(𝐃_T e_j,e_i)` with `i < j`. -/
def upper₀ (I : Upper) : ℝ × M → ℝ := F.conn 0 I.1.2 I.1.1

/-- The length of the derivatives of an array in the four frame directions. -/
def dframe {ι : Type*} [Fintype ι] (a : ι → ℝ × M → ℝ) (p : ℝ × M) : ℝ :=
  √(∑ i, ∑ ν : Fin 4, diff J (a i) p (F.vec ν p)^2)

/-- The length of the derivatives of an array in the three spatial frame directions. -/
def dspace {ι : Type*} [Fintype ι] (a : ι → ℝ × M → ℝ) (p : ℝ × M) : ℝ :=
  √(∑ i, ∑ j : Fin 3, diff J (a i) p (F.vec j.succ p)^2)

theorem dspace_le_dframe {ι : Type*} [Fintype ι] (a : ι → ℝ × M → ℝ) (p : ℝ × M) :
    F.dspace a p ≤ F.dframe a p := by
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
  rw [Fin.sum_univ_succ (n := 3)]
  exact le_add_of_nonneg_left (sq_nonneg _)

variable [IsManifold 𝓘(ℝ,Space) ∞ M]

/-- The connection coefficients are skew in the last two indices. -/
theorem conn_skew (hp : p.1 ∈ J.carrier) (μ β γ : Fin 4) :
    F.conn μ β γ p = -F.conn μ γ β p := by
  have h := D.metric_rule (F.vec_smooth β) (F.vec_smooth γ) hp (F.vec μ p)
  have hs (X Y : ℝ × Space) : D.metric p X Y = D.metric p Y X := by
    rw [PhaseSlab.metric_slice,PhaseSlab.metric_slice,PhaseSlab.slice_symm D hp X.2]
    ring
  rw [diff_constant (fun q hq => F.vec_pair hq β γ) hp,zero_apply,hs (F.vec β p)] at h
  exact eq_neg_of_add_eq_zero_left h.symm

theorem conn_self (hp : p.1 ∈ J.carrier) (μ β : Fin 4) : F.conn μ β β p = 0 :=
  self_eq_neg.mp (F.conn_skew hp μ β β)

omit [IsManifold 𝓘(ℝ,Space) ∞ M] in
/-- The square of a slice vector in the frame. -/
theorem slice_square (hp : p.1 ∈ J.carrier) (v : Space) :
    D.slice p v v = ∑ k, D.slice p v (F.E k p)^2 := by
  obtain ⟨c,hc,ho⟩ := F.exists_basis_at hp
  refine ((ho.squared v).trans (Finset.sum_congr rfl fun k _ =>
    congrArg (·^2) (ho.coord v k).symm)).trans (Finset.sum_congr rfl fun k _ => ?_)
  rw [hc k]
  rfl

/-- The spatial frame derivatives of a smooth array have the length of its slice gradients. -/
theorem dspace_eq {ι : Type*} [Fintype ι] {a : ι → ℝ × M → ℝ}
    (ha : ∀ i, SmoothFunction J Space (a i)) (hp : p.1 ∈ J.carrier) :
    F.dspace a p = dsize D a p := by
  refine congrArg Real.sqrt (Finset.sum_congr rfl fun i _ => ?_)
  rw [F.slice_square hp]
  refine Finset.sum_congr rfl fun k _ => congrArg (·^2) ?_
  exact (PhaseSlab.diff_slice (ha i) hp D (F.E k p)).trans (D.grad_pair hp (a i) (F.E k p)).symm

private theorem grad_square (hp : p.1 ∈ J.carrier) (μ : Fin 4) :
    ∑ I : Fin 4 × Fin 4, D.slice p (D.grad p (F.conn μ I.1 I.2)) (D.grad p (F.conn μ I.1 I.2)) =
      2 * ∑ I : Upper, D.slice p (D.grad p (F.conn μ I.1.2 I.1.1))
        (D.grad p (F.conn μ I.1.2 I.1.1)) := by
  have hg (β γ : Fin 4) : D.grad p (F.conn μ β γ) = -D.grad p (F.conn μ γ β) :=
    D.grad_neg fun x => F.conn_skew (p := (p.1,x)) hp μ β γ
  refine sum_upper (s := fun β γ => D.slice p (D.grad p (F.conn μ β γ)) (D.grad p (F.conn μ β γ)))
    (fun β γ => ?_) fun β => ?_
  · rw [hg β γ,map_neg,map_neg,neg_apply,neg_neg]
  · have h : (2:ℝ) • D.grad p (F.conn μ β β) = 0 := by
      rw [two_smul]
      exact add_eq_zero_iff_eq_neg.mpr (hg β β)
    rw [(smul_eq_zero.mp h).resolve_left two_ne_zero,map_zero]

private theorem conn_square (hp : p.1 ∈ J.carrier) (μ : Fin 4) :
    ∑ I : Fin 4 × Fin 4, F.conn μ I.1 I.2 p^2 = 2 * ∑ I : Upper, F.conn μ I.1.2 I.1.1 p^2 :=
  sum_upper (s := fun β γ => F.conn μ β γ p^2)
    (fun β γ => by rw [F.conn_skew hp μ β γ,neg_sq])
      fun β => by rw [F.conn_self hp,zero_pow two_ne_zero]

private theorem sqrt_double {x y : ℝ} (h : x = 2 * y) : √x = √2 * √y := by
  rw [h,Real.sqrt_mul zero_le_two]

/-- The full arrays have `√2` times the length of their strict triangles. -/
theorem size_full (hp : p.1 ∈ J.carrier) : size F.spatial p = √2 * size F.upper p ∧
    size F.temporal p = √2 * size F.upper₀ p := by
  refine ⟨sqrt_double ?_,sqrt_double (F.conn_square hp 0)⟩
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type,Finset.mul_sum]
  exact Finset.sum_congr rfl fun μ _ => F.conn_square hp μ.succ

/-- The slice gradients of the full arrays have `√2` times the length of the gradients of their
strict triangles. -/
theorem dsize_full (hp : p.1 ∈ J.carrier) : dsize D F.spatial p = √2 * dsize D F.upper p ∧
    dsize D F.temporal p = √2 * dsize D F.upper₀ p := by
  refine ⟨sqrt_double ?_,sqrt_double (F.grad_square hp 0)⟩
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type,Finset.mul_sum]
  exact Finset.sum_congr rfl fun μ _ => F.grad_square hp μ.succ

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]

/-- Field (3) of a prepared buffer. The suprema run over every time of the slab. The derivatives
of `A = (A₁,A₂,A₃)` are taken in the four frame directions, those of `A₀` in the spatial ones. -/
structure Small (η : ℝ) : Prop where
  spatial : (⨆ t ∈ J.carrier, eLpNorm (fun x => size F.upper (t,x)) 2 (sliceVolume D t)) +
    (⨆ t ∈ J.carrier, eLpNorm (fun x => F.dframe F.upper (t,x)) 2 (sliceVolume D t)) ≤
      ENNReal.ofReal η
  temporal : (⨆ t ∈ J.carrier, eLpNorm (fun x => size F.upper₀ (t,x)) 4 (sliceVolume D t)) +
    (⨆ t ∈ J.carrier, eLpNorm (fun x => F.dspace F.upper₀ (t,x)) 2 (sliceVolume D t)) ≤
      ENNReal.ofReal η

/-- Field (3) bounds the four norms of the full arrays by `2√2 η`. -/
theorem Small.total_le {F : SliceFrame D} {η t : ℝ} (h : F.Small η) (ht : t ∈ J.carrier) :
    F.total t ≤ ENNReal.ofReal (2*√2*η) := by
  have hc (f g : M → ℝ) (q : ℝ≥0∞) (he : ∀ x, f x = √2 * g x) :
      eLpNorm f q (sliceVolume D t) = ENNReal.ofReal √2 * eLpNorm g q (sliceVolume D t) := by
    rw [show f = √2 • g from funext he,eLpNorm_const_smul,Real.enorm_of_nonneg (Real.sqrt_nonneg _)]
  have hu (I) : SmoothFunction J Space (F.upper I) := F.conn_smooth _ _ _
  have hv (I) : SmoothFunction J Space (F.upper₀ I) := F.conn_smooth _ _ _
  have h1 : eLpNorm (fun x => dsize D F.upper (t,x)) 2 (sliceVolume D t) ≤
      eLpNorm (fun x => F.dframe F.upper (t,x)) 2 (sliceVolume D t) :=
    eLpNorm_mono_real fun x => by
      rw [← F.dspace_eq hu (p := (t,x)) ht,
        Real.norm_of_nonneg (show 0 ≤ F.dspace F.upper (t,x) from Real.sqrt_nonneg _)]
      exact F.dspace_le_dframe _ _
  have h2 : (fun x => dsize D F.upper₀ (t,x)) = fun x => F.dspace F.upper₀ (t,x) :=
    funext fun x => (F.dspace_eq hv (p := (t,x)) ht).symm
  have ha := (add_le_add (le_iSup₂ (f := fun t (_ : t ∈ J.carrier) =>
    eLpNorm (fun x => size F.upper (t,x)) 2 (sliceVolume D t)) t ht)
      (h1.trans (le_iSup₂ (f := fun t (_ : t ∈ J.carrier) =>
        eLpNorm (fun x => F.dframe F.upper (t,x)) 2 (sliceVolume D t)) t ht))).trans h.spatial
  have hb := (add_le_add (le_iSup₂ (f := fun t (_ : t ∈ J.carrier) =>
    eLpNorm (fun x => size F.upper₀ (t,x)) 4 (sliceVolume D t)) t ht)
      (le_iSup₂ (f := fun t (_ : t ∈ J.carrier) =>
        eLpNorm (fun x => F.dspace F.upper₀ (t,x)) 2 (sliceVolume D t)) t ht)).trans h.temporal
  rw [total,hc _ _ 2 fun x => (F.size_full (p := (t,x)) ht).1,
    hc _ _ 2 fun x => (F.dsize_full (p := (t,x)) ht).1,
    hc _ _ 4 fun x => (F.size_full (p := (t,x)) ht).2,
    hc _ _ 2 fun x => (F.dsize_full (p := (t,x)) ht).2,h2,← mul_add,add_assoc,← mul_add,← mul_add]
  refine (mul_le_mul_right (add_le_add ha hb) _).trans_eq ?_
  rw [← two_mul,mul_assoc 2,ENNReal.ofReal_mul zero_le_two,
    ENNReal.ofReal_mul (Real.sqrt_nonneg _),ENNReal.ofReal_ofNat]
  ring

end SliceFrame
end Curvature.Optical.Buffer
