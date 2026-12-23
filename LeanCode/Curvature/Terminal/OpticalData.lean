import Curvature.Terminal.PreparedInput

/-!
# Optical bounds from a prepared seed and slab coefficients

Lemma 131.25, `st:fd198-2:optical-data`. The phase `p_+` of a prepared input has a gradient of
length in `[3/4,5/4]`, a Hessian bound and a chart constant that depend on the input alone. With
smooth coefficients `g,n` on `[0,L] × ℝ³`, `Λ⁻¹e ≤ g ≤ Λe` and `ν ≤ n ≤ 1`, the triple `(g,n,p_+)`
is a datum on the normal slab. The square sums over all ordered Cartesian partial derivatives and
all entries bound the operator norms by Cauchy--Schwarz, once for each slot.
-/

open Filter Set Manifold
open scoped ContDiff Topology Manifold Matrix Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.Terminal

open Angular (Space Sphere)
open Extension.Radial (partial₁ partial₂)
open Initial.Annulus (Parameters)
open Optical (NormalBounds NormalData Slab.Smooth)
open Optical.NormalData (Mat bilinear bilinear_eq minus plus signed)
open Parabolic (spatialDeriv)
open Sobolev (axis)

set_option synthInstance.maxSize 2048

/-- The hypotheses on the coefficients. The metric g is symmetric with `Λ⁻¹e ≤ g ≤ Λe`, the lapse
satisfies `ν ≤ n ≤ 1`, both are smooth on `[0,L] × ℝ³` with local extensions across the caps. The
numbers `B₁,B₂` bound the square sums of the ordered Cartesian derivatives `D_x^jg` and `D_x^jn` at
every point, for `j = 1,2`. Everything is stated for the entries. -/
structure SlabCoefficients (L ν Λ B₁ B₂ : ℝ) (g : ℝ × Space → Matrix (Fin 3) (Fin 3) ℝ)
    (n : ℝ × Space → ℝ) : Prop where
  time_pos : 0 < L
  lower : ν ∈ Ioc (0:ℝ) 1
  one_le : 1 ≤ Λ
  smooth_g : ∀ a b, Slab.Smooth (Icc 0 L) fun z => g z a b
  smooth_n : Slab.Smooth (Icc 0 L) n
  symmetric : ∀ t ∈ Icc 0 L, ∀ x, (g (t,x)).IsSymm
  comparable : ∀ t ∈ Icc 0 L, ∀ x (v : Space), Λ⁻¹ * ‖v‖^2 ≤ v.ofLp ⬝ᵥ g (t,x) *ᵥ v.ofLp ∧
    v.ofLp ⬝ᵥ g (t,x) *ᵥ v.ofLp ≤ Λ * ‖v‖^2
  lapse : ∀ t ∈ Icc 0 L, ∀ x, n (t,x) ∈ Icc ν 1
  first_g : ∀ t ∈ Icc 0 L, ∀ x,
    √(∑ i, ∑ a, ∑ b, partial₁ i (fun y => g (t,y) a b) x ^ 2) ≤ B₁
  first_n : ∀ t ∈ Icc 0 L, ∀ x, √(∑ i, partial₁ i (fun y => n (t,y)) x ^ 2) ≤ B₁
  second_g : ∀ t ∈ Icc 0 L, ∀ x,
    √(∑ i, ∑ j, ∑ a, ∑ b, partial₂ i j (fun y => g (t,y) a b) x ^ 2) ≤ B₂
  second_n : ∀ t ∈ Icc 0 L, ∀ x, √(∑ i, ∑ j, partial₂ i j (fun y => n (t,y)) x ^ 2) ≤ B₂

namespace SlabCoefficients

/-! ### Operator norms and square sums -/

/-- The operator norm of a matrix is at most its square sum. -/
theorem matrix_le (A : Mat) : ‖A‖ ≤ √(∑ a, ∑ b, A a b ^ 2) := by
  rw [← Optical.NormalData.op_norm A]
  refine Real.le_sqrt_of_sq_le ?_
  rw [← frobenius_norm_sq A]
  exact pow_le_pow_left₀ (norm_nonneg _) (opNorm_le_frobenius A) 2

/-- Cauchy--Schwarz in one derivative slot. -/
theorem slot_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (T : Space →L[ℝ] V)
    {c : Fin 3 → ℝ} (h : ∀ i, ‖T (axis i)‖ ≤ √(c i)) (hc : ∀ i, 0 ≤ c i) :
    ‖T‖ ≤ √(∑ i, c i) := by
  refine T.opNorm_le_bound (Real.sqrt_nonneg _) fun v => ?_
  have hv : T v = ∑ i, v i • T (axis i) := by
    conv_lhs => rw [← Sobolev.sum_coord_axis v]
    simp only [map_sum,map_smul]
  have h₁ : ‖T v‖ ≤ ∑ i, |v i| * √(c i) := by
    rw [hv]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (h i) (abs_nonneg _)
  refine h₁.trans ((Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans (le_of_eq ?_))
  simp only [sq_abs,Real.sq_sqrt (hc _)]
  rw [mul_comm,EuclideanSpace.norm_eq]
  simp only [Real.norm_eq_abs,sq_abs]

private theorem fderiv_linear {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {F : Space → V} {x : Space}
    (hF : DifferentiableAt ℝ F x) (ℓ : V →L[ℝ] W) (v : Space) :
    fderiv ℝ (fun y => ℓ (F y)) x v = ℓ (fderiv ℝ F x v) :=
  congrArg (fun T : Space →L[ℝ] W => T v) (ℓ.hasFDerivAt.comp x hF.hasFDerivAt).fderiv

/-- The operator norms of the first two spatial derivatives, for a target whose norm is bounded by
the square sum of finitely many linear components. -/
theorem derivatives_le {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
    (ℓ : ι → V →L[ℝ] ℝ) (hV : ∀ v, ‖v‖ ≤ √(∑ c, ℓ c v ^ 2)) {F : ℝ × Space → V} {t : ℝ}
    (hF : ContDiff ℝ ∞ fun x => F (t,x)) (x : Space) :
    ‖spatialDeriv F (t,x)‖ ≤ √(∑ i, ∑ c, partial₁ i (fun y => ℓ c (F (t,y))) x ^ 2) ∧
      ‖spatialDeriv (spatialDeriv F) (t,x)‖ ≤
        √(∑ i, ∑ j, ∑ c, partial₂ i j (fun y => ℓ c (F (t,y))) x ^ 2) := by
  have hF' : ContDiff ℝ ∞ fun y => spatialDeriv F (t,y) := hF.fderiv_right (by simp)
  have h₁ (y : Space) (i : Fin 3) (c : ι) :
      partial₁ i (fun y => ℓ c (F (t,y))) y = ℓ c (spatialDeriv F (t,y) (axis i)) :=
    fderiv_linear (hF.differentiable (by simp) y) (ℓ c) (axis i)
  have h₂ (i j : Fin 3) (c : ι) : partial₂ i j (fun y => ℓ c (F (t,y))) x =
      ℓ c (spatialDeriv (spatialDeriv F) (t,x) (axis i) (axis j)) := by
    have he : partial₁ j (fun y => ℓ c (F (t,y))) = fun y =>
        ((ℓ c).comp (ContinuousLinearMap.apply ℝ V (axis j))) (spatialDeriv F (t,y)) :=
      funext fun y => h₁ y j c
    rw [partial₂,he]
    exact fderiv_linear (hF'.differentiable (by simp) x) _ (axis i)
  have hs (u : ι → ℝ) : 0 ≤ ∑ c, u c ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  constructor
  · refine slot_le _ (fun i => ?_) fun i => hs _
    simp only [h₁]
    exact hV _
  · refine slot_le _ (fun i => slot_le _ (fun j => ?_) fun j => hs _) fun i =>
      Finset.sum_nonneg fun j _ => hs _
    simp only [h₂]
    exact hV _

private def entry (ab : Fin 3 × Fin 3) : Mat →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℝ ab.1 ab.2)

/-- The operator norms of the first two spatial derivatives of a matrix field. -/
theorem matrix_derivatives {F : ℝ × Space → Mat} {t : ℝ} (hF : ContDiff ℝ ∞ fun x => F (t,x))
    (x : Space) :
    ‖spatialDeriv F (t,x)‖ ≤ √(∑ i, ∑ a, ∑ b, partial₁ i (fun y => F (t,y) a b) x ^ 2) ∧
      ‖spatialDeriv (spatialDeriv F) (t,x)‖ ≤
        √(∑ i, ∑ j, ∑ a, ∑ b, partial₂ i j (fun y => F (t,y) a b) x ^ 2) := by
  have h := derivatives_le entry (fun A => (matrix_le A).trans_eq (by
    rw [Fintype.sum_prod_type]; rfl)) hF x
  simp only [Fintype.sum_prod_type] at h
  exact h

/-- The norms of the first two spatial derivatives of a function. -/
theorem scalar_derivatives {f : ℝ × Space → ℝ} {t : ℝ} (hf : ContDiff ℝ ∞ fun x => f (t,x))
    (x : Space) :
    ‖spatialDeriv f (t,x)‖ ≤ √(∑ i, partial₁ i (fun y => f (t,y)) x ^ 2) ∧
      ‖spatialDeriv (spatialDeriv f) (t,x)‖ ≤
        √(∑ i, ∑ j, partial₂ i j (fun y => f (t,y)) x ^ 2) := by
  have h := derivatives_le (fun _ : Unit => ContinuousLinearMap.id ℝ ℝ) (fun a => by
    simp [Real.sqrt_sq_eq_abs]) hf x
  simp only [Fintype.sum_unique] at h
  exact h

/-- A matrix field with smooth entries is smooth up to the caps. -/
theorem slab_matrix {J : Set ℝ} {g : ℝ × Space → Mat}
    (h : ∀ a b, Slab.Smooth J fun z => g z a b) : Slab.Smooth J g := by
  intro z hz
  choose U k ho hU hk he using fun ab : Fin 3 × Fin 3 => h ab.1 ab.2 z hz
  refine ⟨⋂ ab, U ab,fun y => ∑ ab : Fin 3 × Fin 3, k ab y • Matrix.single ab.1 ab.2 (1:ℝ),
    isOpen_iInter_of_finite ho,mem_iInter.mpr hU,?_,?_⟩
  · exact ContDiffOn.sum fun ab _ => ((hk ab).mono (iInter_subset _ _)).smul contDiffOn_const
  · filter_upwards [eventually_all.mpr he] with y hy
    simp only [hy]
    rw [Fintype.sum_prod_type]
    simp only [Matrix.smul_single,smul_eq_mul,mul_one]
    exact (Matrix.matrix_eq_sum_single (g y)).symm

variable {L ν Λ B₁ B₂ : ℝ} {g : ℝ × Space → Mat} {n : ℝ × Space → ℝ}
    (h : SlabCoefficients L ν Λ B₁ B₂ g n)
include h

theorem start : (0:ℝ) ∈ Icc 0 L := left_mem_Icc.mpr h.time_pos.le

theorem nonneg : 0 ≤ B₁ ∧ 0 ≤ B₂ :=
  ⟨(Real.sqrt_nonneg _).trans (h.first_n 0 h.start 0),
    (Real.sqrt_nonneg _).trans (h.second_n 0 h.start 0)⟩

theorem lower_pos : 0 < min ν Λ⁻¹ :=
  lt_min h.lower.1 (inv_pos.mpr (zero_lt_one.trans_le h.one_le))

theorem ordered : min ν Λ⁻¹ ≤ Λ := (min_le_left _ _).trans (h.lower.2.trans h.one_le)

end SlabCoefficients

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}

namespace PreparedInput
variable {P : InputChoices p} (D : PreparedInput P) {L ν Λ B₁ B₂ : ℝ} {g : ℝ × Space → Mat}
    {n : ℝ × Space → ℝ}

/-- The Hessian constant `K_seed` of the seed. The gradient and chart constants are numerical. -/
def Kseed : ℝ := Optical.PreparedInitial.M₀ D.U

theorem Kseed_nonneg : 0 ≤ D.Kseed := by
  let w : Sphere := ⟨axis 0,mem_sphere_zero_iff_norm.mpr (Sobolev.norm_axis 0)⟩
  exact (norm_nonneg (Optical.Dxx (D.phase plus) w 0)).trans
    ((D.phase_estimates plus).2.2.2.1 w 0)

/-- The bounds `(L,min(ν,Λ⁻¹),Λ,B₁,B₂,K_seed,3/4,5/4,2)`. -/
def normalBounds (h : SlabCoefficients L ν Λ B₁ B₂ g n) : NormalBounds where
  L := L
  m := min ν Λ⁻¹
  M := Λ
  B₁ := B₁
  B₂ := B₂
  K₀ := D.Kseed
  c₀ := 3/4
  C₀ := 5/4
  A₀ := 2
  time_pos := h.time_pos
  lower_pos := h.lower_pos
  ordered := h.ordered
  first_nonneg := h.nonneg.1
  second_nonneg := h.nonneg.2
  hessian_nonneg := D.Kseed_nonneg
  initial_pos := by norm_num
  initial_ordered := by norm_num
  one_le := one_le_two

/-- The datum `(g,n,p_+)` on the normal slab. -/
def normalData (h : SlabCoefficients L ν Λ B₁ B₂ g n) : NormalData (D.normalBounds h) where
  n := n
  g := g
  a := D.phase plus
  smooth_n := h.smooth_n
  smooth_g := SlabCoefficients.slab_matrix h.smooth_g
  lapse t ht x := ⟨(min_le_left _ _).trans (h.lapse t ht x).1,(h.lapse t ht x).2.trans h.one_le⟩
  symmetric := h.symmetric
  metric t ht x v := by
    rw [bilinear_eq]
    exact ⟨(mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans
      (h.comparable t ht x v).1,(h.comparable t ht x v).2⟩
  first t ht x := max_le
    ((SlabCoefficients.scalar_derivatives (h.smooth_n.spatial ht) x).1.trans (h.first_n t ht x))
    ((SlabCoefficients.matrix_derivatives
      ((SlabCoefficients.slab_matrix h.smooth_g).spatial ht) x).1.trans (h.first_g t ht x))
  second t ht x := max_le
    ((SlabCoefficients.scalar_derivatives (h.smooth_n.spatial ht) x).2.trans (h.second_n t ht x))
    ((SlabCoefficients.matrix_derivatives
      ((SlabCoefficients.slab_matrix h.smooth_g).spatial ht) x).2.trans (h.second_g t ht x))
  smooth_a := (D.phase_estimates plus).1
  gradient := (D.phase_estimates plus).2.2.1
  hessian := (D.phase_estimates plus).2.2.2.1
  charts := (D.phase_estimates plus).2.2.2.2.1

/-- **Lemma** `st:fd198-2:optical-data`. The reals `K_seed` and `A_seed` depend on the prepared
input alone. For all slab coefficients `(g,n,p_+)` is a datum of `st:fd031-1:normal-data` with the
bounds `(L,min(ν,Λ⁻¹),Λ,B₁,B₂,K_seed,3/4,5/4,A_seed)`, and its phase `a_-` is `p_-`. -/
theorem optical_data : ∃ Kseed Aseed : ℝ, 0 ≤ Kseed ∧ 1 ≤ Aseed ∧
    ∀ {L ν Λ B₁ B₂ : ℝ} {g : ℝ × Space → Mat} {n : ℝ × Space → ℝ},
      SlabCoefficients L ν Λ B₁ B₂ g n → ∃ (B : NormalBounds) (N : NormalData B),
        (B.L = L ∧ B.m = min ν Λ⁻¹ ∧ B.M = Λ ∧ B.B₁ = B₁ ∧ B.B₂ = B₂ ∧ B.K₀ = Kseed ∧
          B.c₀ = 3/4 ∧ B.C₀ = 5/4 ∧ B.A₀ = Aseed) ∧
        N.g = g ∧ N.n = n ∧ N.a = D.phase plus ∧
        signed N.a plus = D.phase plus ∧ signed N.a minus = D.phase minus := by
  refine ⟨D.Kseed,2,D.Kseed_nonneg,one_le_two,fun h => ⟨D.normalBounds h,D.normalData h,
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,Optical.NormalData.signed_plus _,?_⟩⟩
  change signed (D.phase plus) minus = signed (Optical.InitialCap.reflected D.U) minus
  rw [phase,Optical.NormalData.signed_plus]

end PreparedInput
end Curvature.Terminal
