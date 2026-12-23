import Curvature.Coulomb.Window.DivergenceTrace
import Curvature.Weighted.WeakCalculus.Classical

/-!
# Coordinate data and their size

Definition `st:coulomb:data`. The arrays `h = (g_ij - δ_ij)` and `(k_ij)` take values in the
matrices with the Frobenius norm. The norms use Lebesgue measure and the square sum over the
ordered coordinate derivatives. The tensor `k` is trace free and divergence free for `g`.
-/

open Filter MeasureTheory Set Manifold Function
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Coulomb

open Harmonic (X)
open CoordinateDensity (matrix density)
open Sobolev (axis)

local notation "I" => 𝓘(ℝ, X)
local notation "ξ" => OpenPartialHomeomorph.refl X

section Norms

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The norm `‖Dʲ F‖_p` for `dx`, with the square sum over the ordered derivative indices. -/
def orderNorm (j : ℕ) (p : ℝ≥0∞) (F : X → V) : ℝ≥0∞ := eLpNorm (ordered j F) p volume

/-- `‖F‖_{H¹} = ‖F‖₂ + ‖DF‖₂`. -/
def normOne (F : X → V) : ℝ≥0∞ := eLpNorm F 2 volume + orderNorm 1 2 F

/-- `‖F‖_{H²} = ‖F‖_{H¹} + ‖D²F‖₂`. -/
def normTwo (F : X → V) : ℝ≥0∞ := normOne F + orderNorm 2 2 F

theorem norm_ordered (j : ℕ) (F : X → V) (x : X) : ‖ordered j F x‖ =
    √(∑ J : Fin j → Fin 3, ‖iteratedFDeriv ℝ j F x fun a => axis (J a)‖ ^ 2) :=
  PiLp.norm_eq_of_L2 _

/-- The square sum of the first derivatives. -/
theorem norm_ordered_one (F : X → V) (x : X) :
    ‖ordered 1 F x‖ = √(∑ i, ‖fderiv ℝ F x (axis i)‖ ^ 2) := by
  rw [norm_ordered,← (Equiv.funUnique (Fin 1) (Fin 3)).symm.sum_comp]
  refine congrArg Real.sqrt (Finset.sum_congr rfl fun i _ => ?_)
  rw [iteratedFDeriv_one_apply]
  rfl

/-- The square sum of the second derivatives. -/
theorem norm_ordered_two (F : X → V) (x : X) : ‖ordered 2 F x‖ =
    √(∑ i, ∑ j, ‖fderiv ℝ (fderiv ℝ F) x (axis i) (axis j)‖ ^ 2) := by
  rw [norm_ordered,← (finTwoArrowEquiv (Fin 3)).symm.sum_comp,Fintype.sum_prod_type]
  refine congrArg Real.sqrt (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
  rw [iteratedFDeriv_two_apply]
  rfl

theorem ordered_continuous {F : X → V} (hF : ContDiff ℝ ∞ F) (j : ℕ) :
    Continuous (ordered j F) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun J => ?_)
  exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin j => X) V
    fun a => axis (J a)).continuous.comp (hF.continuous_iteratedFDeriv (mod_cast le_top))

/-- The classical arrays are the weak ones. -/
theorem hasOrdered {F : X → V} (hF : ContDiff ℝ ∞ F) (j : ℕ) :
    HasOrdered ⊤ j F (ordered j F) := by
  intro J
  have h := Sobolev.directional_weak (μ := volume) (Ω := (⊤ : TopologicalSpace.Opens X))
    (vs := List.ofFn fun a => axis (J a))
    ((hF.contDiffOn (s := univ)).of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl _)) le_rfl
  have he := Sobolev.directional_eq_iteratedFDeriv isOpen_univ
    ((hF.contDiffOn (s := univ)).of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl j)) le_rfl
    fun a => axis (J a)
  exact h.congr EventuallyEq.rfl (.of_forall fun x => he (mem_univ x))

end Norms

section Arrays

/-- The array `h = (g_ij - δ_ij)`. -/
def deviation (g : BilinearField I X) (y : X) : Mat₃ := matrix g y - 1

theorem deviation_apply (g : BilinearField I X) (y : X) (i j : Fin 3) :
    deviation g y i j = g y (axis i) (axis j) - if i = j then 1 else 0 := by
  rw [deviation,Matrix.sub_apply,Matrix.one_apply]
  congr 1

/-- The array `(k_ij)`. -/
def components₂ (k : Field X ℝ 2) (y : X) : Mat₃ := Matrix.of fun i j => k y ![axis i,axis j]

/-- `η = ‖h‖_∞ + ‖Dh‖₂ + ‖D²h‖₂ + ‖k‖_{H¹}`. -/
def eta (g : BilinearField I X) (k : Field X ℝ 2) : ℝ≥0∞ :=
  eLpNorm (deviation g) ⊤ volume + orderNorm 1 2 (deviation g) + orderNorm 2 2 (deviation g) +
    normOne (components₂ k)

/-- A smooth function with matrix values has smooth entries, and conversely. -/
theorem smooth_matrix {F : X → Mat₃} : ContDiff ℝ ∞ F ↔ ∀ i j, ContDiff ℝ ∞ fun y => F y i j := by
  constructor
  · intro h i j
    exact (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℝ i j)).contDiff.comp h
  · intro h
    have he : F = fun y => ∑ i, ∑ j, F y i j • Matrix.single i j (1:ℝ) := by
      funext y
      conv_lhs => rw [Matrix.matrix_eq_sum_single (F y)]
      simp only [Matrix.smul_single,smul_eq_mul,mul_one]
    rw [he]
    exact ContDiff.sum fun i _ => ContDiff.sum fun j _ => (h i j).smul contDiff_const

theorem deviation_smooth {g : BilinearField I X} (hg : IsRiemannian I g) :
    ContDiff ℝ ∞ (deviation g) := by
  refine smooth_matrix.mpr fun i j => ?_
  have h := contDiffOn_univ.mp (((CoordinateDensity.metric_on hg).smooth.clm_apply
    (contDiffOn_const (c := axis i))).clm_apply (contDiffOn_const (c := axis j)))
  have he : (fun y => deviation g y i j) = fun y => CoordinateDensity.form g y (axis i) (axis j) -
      if i = j then 1 else 0 := funext fun y => by
    rw [deviation,Matrix.sub_apply,Matrix.one_apply]
    rfl
  rw [he]
  exact h.sub contDiff_const

theorem components₂_smooth {k : Field X ℝ 2} (hk : Smooth k) : ContDiff ℝ ∞ (components₂ k) := by
  refine smooth_matrix.mpr fun i j => ?_
  have h := contDiffOn_univ.mp (hk.entries refl_chart ![i,j])
  have he : (fun y => components₂ k y i j) = entry ξ k ![i,j] := funext fun y => by
    rw [entry_refl]
    change k y ![axis i,axis j] = _
    congr 1
    funext a
    fin_cases a <;> rfl
  rw [he]
  exact h

/-- The coordinate formula `∇_l k_ij = ∂_l k_ij - Γᵃ_li k_aj - Γᵃ_lj k_ia`. -/
theorem cov_components {g : BilinearField I X} (hg : IsRiemannian I g) {k : Field X ℝ 2}
    (hk : Smooth k) (y : X) (l i j : Fin 3) :
    cov hg.toSmoothMetric k y ![axis l,axis i,axis j] =
      fderiv ℝ (fun z => components₂ k z i j) y (axis l) -
        ∑ a, symbol g a l i y * components₂ k y a j -
          ∑ a, symbol g a l j y * components₂ k y i a := by
  have h := hk.entry_cov hg.toSmoothMetric refl_chart l ![i,j] (mem_univ y)
  have h₁ : entry ξ (cov hg.toSmoothMetric k) (Fin.cons l ![i,j]) y =
      cov hg.toSmoothMetric k y ![axis l,axis i,axis j] := by
    rw [entry_refl]
    congr 1
    funext a
    fin_cases a <;> rfl
  have h₂ (a b : Fin 3) : entry ξ k ![a,b] = fun z => components₂ k z a b := by
    funext z
    rw [entry_refl]
    change _ = k z ![axis a,axis b]
    congr 1
    funext c
    fin_cases c <;> rfl
  have h₃ : slots g ξ k l ![i,j] y = ∑ a, symbol g a l i y * components₂ k y a j +
      ∑ a, symbol g a l j y * components₂ k y i a := by
    rw [slots,Fin.sum_univ_two,coefficients_refl]
    have hu (a : Fin 3) : update ![i,j] 0 a = ![a,j] := by
      funext c
      fin_cases c <;> rfl
    have hv (a : Fin 3) : update ![i,j] 1 a = ![i,a] := by
      funext c
      fin_cases c <;> rfl
    simp only [hu,hv,h₂]
    rfl
  rw [h₁,h₂ i j,h₃] at h
  linarith

end Arrays

/-- A coordinate datum `(g,k)` on `ℝ³`: a smooth Riemannian metric and a smooth symmetric
two-tensor with `gⁱʲk_ij = 0` and `gⁱˡ∇_l k_ij = 0`. The arrays satisfy `h ∈ L^∞`,
`Dh, D²h ∈ L²` and `k ∈ H¹` for `dx`. -/
structure Datum (g : BilinearField I X) (k : Field X ℝ 2) : Prop where
  riemannian : IsRiemannian I g
  smooth : Smooth k
  symm : ∀ (y : X) (u v : X), k y ![u,v] = k y ![v,u]
  trace : ∀ y, ∑ i, ∑ j, (matrix g y)⁻¹ i j * k y ![axis i,axis j] = 0
  divergence : ∀ y j, ∑ i, ∑ l, (matrix g y)⁻¹ i l *
    cov riemannian.toSmoothMetric k y ![axis l,axis i,axis j] = 0
  bounded : MemLp (deviation g) ⊤ volume
  first : MemLp (ordered 1 (deviation g)) 2 volume
  second : MemLp (ordered 2 (deviation g)) 2 volume
  tensor : MemLp (components₂ k) 2 volume
  tensor_first : MemLp (ordered 1 (components₂ k)) 2 volume

namespace Datum

variable {g : BilinearField I X} {k : Field X ℝ 2} (D : Datum g k)
include D

theorem eta_lt_top : eta g k < ⊤ :=
  ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr
    ⟨D.bounded.2,D.first.2⟩,D.second.2⟩,ENNReal.add_lt_top.mpr ⟨D.tensor.2,D.tensor_first.2⟩⟩

/-- The invariant form of the first condition, `tr_g k = 0`. -/
theorem traceForm_zero (y : X) : traceForm D.riemannian k y = 0 := by
  rw [traceForm_refl]
  refine Eq.trans ?_ (D.trace y)
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [entry_refl,smul_eq_mul]
  congr 2
  funext a
  fin_cases a <;> rfl

end Datum

/-- For smooth tensors which satisfy the pointwise conditions, finiteness of `η` is the
requirement on the norms. -/
theorem datum_of_eta {g : BilinearField I X} {k : Field X ℝ 2} (hg : IsRiemannian I g)
    (hk : Smooth k) (hs : ∀ (y : X) (u v : X), k y ![u,v] = k y ![v,u])
    (ht : ∀ y, ∑ i, ∑ j, (matrix g y)⁻¹ i j * k y ![axis i,axis j] = 0)
    (hd : ∀ y j, ∑ i, ∑ l, (matrix g y)⁻¹ i l *
      cov hg.toSmoothMetric k y ![axis l,axis i,axis j] = 0) (h : eta g k < ⊤) : Datum g k := by
  obtain ⟨h,h₃,h₄⟩ : _ ∧ _ ∧ _ := ⟨(ENNReal.add_lt_top.mp h).1,
    ENNReal.add_lt_top.mp (ENNReal.add_lt_top.mp h).2⟩
  obtain ⟨h,h₂⟩ := ENNReal.add_lt_top.mp h
  obtain ⟨h₀,h₁⟩ := ENNReal.add_lt_top.mp h
  have hD := deviation_smooth hg
  have hK := components₂_smooth hk
  exact ⟨hg,hk,hs,ht,hd,⟨hD.continuous.aestronglyMeasurable,h₀⟩,
    ⟨(ordered_continuous hD 1).aestronglyMeasurable,h₁⟩,
    ⟨(ordered_continuous hD 2).aestronglyMeasurable,h₂⟩,
    ⟨hK.continuous.aestronglyMeasurable,h₃⟩,
    ⟨(ordered_continuous hK 1).aestronglyMeasurable,h₄⟩⟩

/-- For any metric `ρ = √(det g_ij)`. -/
theorem density_def (g : BilinearField I X) (y : X) : density g y = √(matrix g y).det := rfl

/-- For any metric `qⁱʲ = ρ gⁱʲ`. -/
theorem flux_def (g : BilinearField I X) (y : X) (i j : Fin 3) :
    flux g y i j = density g y * (matrix g y)⁻¹ i j := rfl

end Curvature.Coulomb
