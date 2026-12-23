import Curvature.Coulomb.Data.NormalFermi
import Curvature.Geometry.SlabMetric.Curvature

/-!
# The connection and the curvature in the basis `(T,∂₁,∂₂,∂₃)`

For `st:fm198-1:coordinate-curvature`. On a slab with `𝐠 = -n²dt² + g` the basis
`F = (T,∂₁,∂₂,∂₃)` has the derivatives `𝐃_iT = -k_i^jF_j`, `𝐃_iF_j = Γ^l_ijF_l - k_ijT`,
`𝐃_tT = g^{ij}(∂_in)F_j` and `𝐃_tF_i = (∂_in)T - nk_i^jF_j`. Their coefficients form matrices `C_μ`,
one for each coordinate direction. The matrix of `R(∂_μ,∂_ν)` is
`∂_μC_ν - ∂_νC_μ + C_μC_ν - C_νC_μ`.
-/

open Filter Module Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Terminal.WindowBounds

open Harmonic (X)
open Optical
open Optical.NormalData (Event)
open Sobolev (axis)

section Split

variable {α : Type*}

/-- The four-tuple with the first entry a and the spatial entries f. -/
def split (a : α) (f : Fin 3 → α) : Fin 4 → α := Fin.cons (α := fun _ => α) a f

@[simp] theorem split_zero (a : α) (f : Fin 3 → α) : split a f 0 = a := rfl
@[simp] theorem split_succ (a : α) (f : Fin 3 → α) (i : Fin 3) : split a f i.succ = f i := rfl

end Split

/-- The coordinate directions `(∂_t,∂₁,∂₂,∂₃)`. -/
def direction : Fin 4 → Event := split ((1:ℝ),(0:X)) fun i => ((0:ℝ),axis i)

variable {J : Time.Domain} (P : SlabMetric J)

/-- The basis `F = (T,∂₁,∂₂,∂₃)`. -/
def mixed (d : Fin 4) (z : Event) : Event := split (P.T z) (fun i => ((0:ℝ),axis i)) d

/-- The partial derivative `∂_μf` of a scalar field within the slab. -/
def part (μ : Fin 4) (f : Event → ℝ) (z : Event) : ℝ := fderivWithin ℝ f P.slab z (direction μ)

/-- The components `g_ij`. -/
def gram (i j : Fin 3) (z : Event) : ℝ := P.h z (axis i) (axis j)

/-- The components `k_ij = -(2n)⁻¹∂_tg_ij`. -/
def shape (i j : Fin 3) (z : Event) : ℝ := -(1/2 * (P.n z)⁻¹ * part P 0 (gram P i j) z)

/-- The components `g^{ij}`. -/
def dual (i j : Fin 3) (z : Event) : ℝ := (Matrix.of fun i j => gram P i j z)⁻¹ i j

/-- The pairings `𝐠(𝐃_μT,∂_m)`: `∂_mn` for `μ = 0` and `-k_im` for `μ = i`. -/
def normalPair (μ : Fin 4) (m : Fin 3) (z : Event) : ℝ :=
  split (part P m.succ P.n z) (fun i => -shape P i m z) μ

/-- The pairings `𝐠(𝐃_μ∂_j,∂_m)`: `-nk_jm` for `μ = 0` and the Christoffel symbols of the first
kind for `μ = i`. -/
def spacePair (μ : Fin 4) (j m : Fin 3) (z : Event) : ℝ :=
  split (-(P.n z * shape P j m z)) (fun i => 1/2 * (part P i.succ (gram P j m) z +
    part P j.succ (gram P i m) z - part P m.succ (gram P i j) z)) μ

/-- The entry `(C_μ)^e_d` of `𝐃_μF_d = ∑_e (C_μ)^e_dF_e`. -/
def coefficient (μ e d : Fin 4) (z : Event) : ℝ :=
  split (split 0 (fun j => normalPair P μ j z) d)
    (fun l => split (∑ m, normalPair P μ m z * dual P m l z)
      (fun j => ∑ m, spacePair P μ j m z * dual P m l z) d) e

/-- The entry `∂_μC_ν - ∂_νC_μ + C_μC_ν - C_νC_μ`. -/
def curvatureEntry (μ ν e d : Fin 4) (z : Event) : ℝ :=
  part P μ (coefficient P ν e d) z - part P ν (coefficient P μ e d) z +
    ∑ f, (coefficient P μ e f z * coefficient P ν f d z -
      coefficient P ν e f z * coefficient P μ f d z)

section Smooth

theorem slab_dense : P.slab ⊆ closure (interior P.slab) := by
  rw [show P.slab = J.carrier ×ˢ (univ : Set X) from rfl, interior_prod_eq, closure_prod_eq,
    interior_univ, closure_univ]
  exact prod_mono_left J.subset_closure_interior

theorem slab_regular {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Event → F}
    (hf : Slab.Smooth J.carrier f) : ContDiffOn ℝ ∞ f P.slab := fun z hz => (hf z hz).regular hz

variable {P} in
theorem part_smooth {f : Event → ℝ} (hf : ContDiffOn ℝ ∞ f P.slab) (μ : Fin 4) :
    ContDiffOn ℝ ∞ (part P μ f) P.slab :=
  (hf.fderivWithin P.unique (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)).clm_apply contDiffOn_const

theorem n_smooth : ContDiffOn ℝ ∞ P.n P.slab := slab_regular P P.smooth_n

theorem gram_smooth (i j : Fin 3) : ContDiffOn ℝ ∞ (gram P i j) P.slab :=
  ((slab_regular P P.smooth_h).clm_apply contDiffOn_const).clm_apply contDiffOn_const

theorem gram_array (z : Event) :
    (Matrix.of fun i j => gram P i j z) = Coulomb.Leaf.array P z.1 z.2 := by
  ext i j
  exact (CoordinateDensity.matrix_apply (fun y : X => P.h (z.1,y)) z.2 i j).symm

variable {z : Event}

theorem gram_symm (hz : z ∈ P.slab) (i j : Fin 3) : gram P i j z = gram P j i z :=
  P.h_symm hz _ _

theorem gram_det (hz : z ∈ P.slab) : 0 < (Matrix.of fun i j => gram P i j z).det := by
  rw [gram_array]
  exact Coulomb.Leaf.array_det P ⟨z.1,hz.1⟩ z.2

theorem dual_gram (hz : z ∈ P.slab) (m n : Fin 3) :
    ∑ l, dual P m l z * gram P l n z = if m = n then 1 else 0 := by
  have h := congrFun (congrFun (Matrix.nonsing_inv_mul _ (gram_det P hz).ne'.isUnit) m) n
  rwa [Matrix.mul_apply, Matrix.one_apply] at h

private theorem det_smooth {M : Event → Matrix (Fin 3) (Fin 3) ℝ} {U : Set Event}
    (h : ∀ i j, ContDiffOn ℝ ∞ (fun z => M z i j) U) : ContDiffOn ℝ ∞ (fun z => (M z).det) U := by
  simp only [Matrix.det_apply]
  exact ContDiffOn.sum fun σ _ => (contDiffOn_prod fun k _ => h _ _).const_smul _

theorem dual_smooth (i j : Fin 3) : ContDiffOn ℝ ∞ (dual P i j) P.slab := by
  have ha : ContDiffOn ℝ ∞ (fun z => (Matrix.of fun i j => gram P i j z).adjugate i j) P.slab := by
    simp only [Matrix.adjugate_apply]
    refine det_smooth fun k l => ?_
    simp only [Matrix.updateRow_apply]
    split_ifs
    · exact contDiffOn_const
    · exact gram_smooth P k l
  refine (((det_smooth fun i j => gram_smooth P i j).inv fun z hz =>
    (gram_det P hz).ne').mul ha).congr fun z hz => ?_
  rw [dual, Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
  rfl

theorem inv_smooth : ContDiffOn ℝ ∞ (fun z => (P.n z)⁻¹) P.slab :=
  (n_smooth P).inv fun _ hz => (P.n_pos hz).ne'

theorem shape_smooth (i j : Fin 3) : ContDiffOn ℝ ∞ (shape P i j) P.slab :=
  ((contDiffOn_const.mul (inv_smooth P)).mul (part_smooth (gram_smooth P i j) 0)).neg

theorem normalPair_smooth (μ : Fin 4) (m : Fin 3) : ContDiffOn ℝ ∞ (normalPair P μ m) P.slab := by
  induction μ using Fin.cases with
  | zero => exact part_smooth (n_smooth P) m.succ
  | succ i => exact (shape_smooth P i m).neg

theorem spacePair_smooth (μ : Fin 4) (j m : Fin 3) :
    ContDiffOn ℝ ∞ (spacePair P μ j m) P.slab := by
  induction μ using Fin.cases with
  | zero => exact ((n_smooth P).mul (shape_smooth P j m)).neg
  | succ i => exact contDiffOn_const.mul (((part_smooth (gram_smooth P j m) i.succ).add
      (part_smooth (gram_smooth P i m) j.succ)).sub (part_smooth (gram_smooth P i j) m.succ))

theorem coefficient_smooth (μ e d : Fin 4) : ContDiffOn ℝ ∞ (coefficient P μ e d) P.slab := by
  induction e using Fin.cases with
  | zero =>
    induction d using Fin.cases with
    | zero => exact contDiffOn_const
    | succ j => exact normalPair_smooth P μ j
  | succ l =>
    induction d using Fin.cases with
    | zero =>
      change ContDiffOn ℝ ∞ (fun z => ∑ m, normalPair P μ m z * dual P m l z) P.slab
      exact ContDiffOn.sum fun m _ => (normalPair_smooth P μ m).mul (dual_smooth P m l)
    | succ j =>
      change ContDiffOn ℝ ∞ (fun z => ∑ m, spacePair P μ j m z * dual P m l z) P.slab
      exact ContDiffOn.sum fun m _ => (spacePair_smooth P μ j m).mul (dual_smooth P m l)

theorem curvatureEntry_smooth (μ ν e d : Fin 4) :
    ContDiffOn ℝ ∞ (curvatureEntry P μ ν e d) P.slab :=
  ((part_smooth (coefficient_smooth P ν e d) μ).sub
    (part_smooth (coefficient_smooth P μ e d) ν)).add
      (ContDiffOn.sum fun f _ => ((coefficient_smooth P μ e f).mul (coefficient_smooth P ν f d)).sub
        ((coefficient_smooth P ν e f).mul (coefficient_smooth P μ f d)))

theorem mixed_smooth (d : Fin 4) : ContDiffOn ℝ ∞ (mixed P d) P.slab := by
  induction d using Fin.cases with
  | zero => exact slab_regular P P.T_slab
  | succ i => exact contDiffOn_const

end Smooth

section Pairings

variable {z : Event} (hz : z ∈ P.slab)
include hz

/-- Two vectors with the same pairings against F are equal. -/
theorem pair_ext {u v : Event} (h₀ : P.metric z u (P.T z) = P.metric z v (P.T z))
    (h : ∀ m, P.metric z u (0,axis m) = P.metric z v (0,axis m)) : u = v := by
  have hn := (P.n_pos hz).ne'
  refine (P.metric_invertible hz).injective (ContinuousLinearMap.ext fun w => ?_)
  have hw : w = (w.1 * P.n z) • P.T z + ∑ m, w.2 m • ((0:ℝ),axis m) := by
    refine Prod.ext ?_ ?_
    · simp [SlabMetric.T, Prod.fst_sum, hn]
    · simp only [SlabMetric.T, Prod.snd_add, Prod.smul_snd, smul_zero, Prod.snd_sum, zero_add]
      exact (Coulomb.sum_axis w.2).symm
  rw [hw]
  simp only [map_add, map_smul, map_sum, h₀, h]

theorem combination_normal (c : Fin 4 → ℝ) :
    P.metric z (∑ e, c e • mixed P e z) (P.T z) = -c 0 := by
  have hs (i : Fin 3) : P.metric z (mixed P i.succ z) (P.T z) = 0 := by
    rw [P.metric_symm hz, P.T_pair hz]
    simp [mixed]
  rw [Fin.sum_univ_succ, map_add, add_apply, map_sum, sum_apply, Finset.sum_eq_zero, add_zero,
    map_smul, smul_apply, mixed, split_zero, P.T_unit hz, smul_eq_mul, mul_neg_one]
  intro i _
  rw [map_smul, smul_apply, hs, smul_zero]

theorem combination_axis (c : Fin 4 → ℝ) (m : Fin 3) :
    P.metric z (∑ e, c e • mixed P e z) (0,axis m) = ∑ l : Fin 3, c l.succ * gram P l m z := by
  have hs (i : Fin 3) : P.metric z (mixed P i.succ z) (0,axis m) = gram P i m z := by
    rw [P.metric_apply]
    simp [mixed, gram]
  rw [Fin.sum_univ_succ, map_add, add_apply, map_sum, sum_apply, map_smul, smul_apply, mixed,
    split_zero, P.T_pair hz]
  simp only [mul_zero, neg_zero, zero_add, map_smul, smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => by rw [← hs i]

theorem part_gram (μ : Fin 4) (i j : Fin 3) :
    part P μ (gram P i j) z = P.dh z (direction μ) (axis i) (axis j) := by
  have hh := (SlabMetric.slab_differentiable P.smooth_h hz).hasFDerivWithinAt
  have h := ((hh.clm_apply (hasFDerivWithinAt_const (axis i : X) z _)).clm_apply
    (hasFDerivWithinAt_const (axis j : X) z _)).fderivWithin (P.unique z hz)
  have h' := DFunLike.congr_fun h (direction μ)
  simp only [add_apply, ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply,
    zero_apply, map_zero, zero_add] at h'
  exact h'

theorem shape_eq (i j : Fin 3) :
    shape P i j z = -(1/2 * (P.n z)⁻¹ * P.dh z (1,0) (axis i) (axis j)) := by
  rw [shape, part_gram P hz]
  rfl

theorem shape_symm (i j : Fin 3) : shape P i j z = shape P j i z := by
  rw [shape_eq P hz, shape_eq P hz, Coulomb.Leaf.dh_symm P hz]

theorem dh_space (i : Fin 4) (v : X) (m : Fin 3) (hi : (direction i).2 = v) :
    P.dh z (1,0) v (axis m) = split 0 (fun i => -(2 * P.n z * shape P i m z)) i := by
  subst hi
  induction i using Fin.cases with
  | zero => simp [direction]
  | succ i =>
    rw [split_succ, shape_eq P hz]
    have hn := (P.n_pos hz).ne'
    simp only [direction, split_succ]
    field_simp

/-- The derivatives of the basis F. -/
theorem cov_mixed (μ d : Fin 4) :
    P.cov (mixed P d) z (direction μ) = ∑ e, coefficient P μ e d z • mixed P e z := by
  have hn := (P.n_pos hz).ne'
  refine pair_ext P hz ?_ fun m => ?_
  · rw [combination_normal P hz]
    induction d using Fin.cases with
    | zero =>
      change P.metric z (P.cov P.T z (direction μ)) (P.T z) = -(0:ℝ)
      rw [P.cov_apply, map_add, add_apply, P.T_deriv hz, P.Γ_apply hz, P.metric_symm hz,
        P.T_pair hz]
      simp only [SlabMetric.T, map_zero, mul_zero, sub_zero, add_zero]
      field_simp
      ring
    | succ j =>
      change P.metric z (P.cov (fun _ => ((0:ℝ),axis j)) z (direction μ)) (P.T z) =
        -normalPair P μ j z
      rw [P.cov_apply, fderivWithin_const_apply, zero_apply, zero_add, P.Γ_apply hz]
      simp only [SlabMetric.T, map_zero, mul_zero, sub_zero, add_zero]
      have ht : P.dh z ((P.n z)⁻¹,(0:X)) = (P.n z)⁻¹ • P.dh z (1,0) := by
        rw [← map_smul, Prod.smul_mk, smul_eq_mul, mul_one, smul_zero]
      rw [ht, smul_apply, smul_apply, dh_space P hz μ _ j rfl]
      induction μ using Fin.cases with
      | zero =>
        simp only [normalPair, split_zero, direction, part, split_succ, SlabMetric.dn, smul_zero]
        field_simp
        ring
      | succ i =>
        simp only [normalPair, split_succ, direction, smul_eq_mul]
        field_simp
        ring
  · rw [combination_axis P hz]
    have hc (q : Fin 3 → ℝ) :
        ∑ l, (∑ m', q m' * dual P m' l z) * gram P l m z = q m := by
      simp only [Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, dual_gram P hz, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, if_true]
    induction d using Fin.cases with
    | zero =>
      refine Eq.trans ?_ (hc fun m' => normalPair P μ m' z).symm
      change P.metric z (P.cov P.T z (direction μ)) (0,axis m) = normalPair P μ m z
      rw [P.shape_pair hz, mul_assoc, dh_space P hz μ _ m rfl]
      induction μ using Fin.cases with
      | zero =>
        simp only [normalPair, split_zero, direction, part, split_succ, SlabMetric.dn, mul_zero,
          zero_add, mul_one]
      | succ i =>
        simp only [normalPair, split_succ, direction, mul_zero, add_zero]
        field_simp
    | succ j =>
      refine Eq.trans ?_ (hc fun m' => spacePair P μ j m' z).symm
      change P.metric z (P.cov (fun _ => ((0:ℝ),axis j)) z (direction μ)) (0,axis m) =
        spacePair P μ j m z
      rw [P.cov_apply, fderivWithin_const_apply, zero_apply, zero_add, P.Γ_apply hz]
      simp only [mul_zero, add_zero, sub_zero]
      induction μ using Fin.cases with
      | zero =>
        have hd := dh_space P hz j.succ (axis j) m rfl
        rw [split_succ] at hd
        simp only [direction, split_zero, map_zero, zero_apply, add_zero, sub_zero, spacePair, hd]
        ring
      | succ i =>
        simp only [spacePair, split_succ, part_gram P hz]
        rfl

end Pairings

section Commutator

variable {P} {z : Event} (hz : z ∈ P.slab)
include hz

theorem connection_differentiable : DifferentiableWithinAt ℝ P.Γ P.slab z := by
  obtain ⟨G,V,hG⟩ := P.exists_germ hz
  refine (((hG.metric.smooth_christoffel.contDiffAt (hG.metric.isOpen.mem_nhds hG.mem)
    ).differentiableAt (by simp)).differentiableWithinAt).congr_of_eventuallyEq ?_
      (hG.christoffel_eq ⟨hz,hG.mem⟩).symm
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (hG.metric.isOpen.mem_nhds hG.mem)] with w hw hv using (hG.christoffel_eq ⟨hw,hv⟩).symm

/-- The curvature is the commutator of two covariant derivatives in constant directions. -/
theorem curvature_commutator {V : Event → Event} (hV : ContDiffOn ℝ ∞ V P.slab) (u v : Event) :
    P.curvature z u v (V z) =
      P.cov (fun w => P.cov V w v) z u - P.cov (fun w => P.cov V w u) z v := by
  have hd := (((hV.fderivWithin P.unique (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)).differentiableOn
    (by simp)) z hz).hasFDerivWithinAt
  have hv := ((hV.differentiableOn (by simp)) z hz).hasFDerivWithinAt
  have hg := (connection_differentiable hz).hasFDerivWithinAt
  have h (a b : Event) : fderivWithin ℝ (fun w => P.cov V w a) P.slab z b =
      fderivWithin ℝ (fderivWithin ℝ V P.slab) P.slab z b a +
        (P.Γ z a (fderivWithin ℝ V P.slab z b) + fderivWithin ℝ P.Γ P.slab z b a (V z)) := by
    have h₁ := ((hd.clm_apply (hasFDerivWithinAt_const a z _)).add
      ((hg.clm_apply (hasFDerivWithinAt_const a z _)).clm_apply hv)).fderivWithin (P.unique z hz)
    have h₂ := DFunLike.congr_fun h₁ b
    simp only [add_apply, ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply,
      zero_apply, map_zero, zero_add] at h₂
    exact h₂
  have hs : fderivWithin ℝ (fderivWithin ℝ V P.slab) P.slab z u v =
      fderivWithin ℝ (fderivWithin ℝ V P.slab) P.slab z v u :=
    (hV z hz).isSymmSndFDerivWithinAt
      (by simpa using (WithTop.coe_le_coe.mpr le_top : ((2:ℕ∞) : WithTop ℕ∞) ≤ ∞)) P.unique
        (slab_dense P hz) hz _ _
  rw [P.cov_apply (fun w => P.cov V w v), P.cov_apply (fun w => P.cov V w u), h, h, P.cov_apply,
    P.cov_apply, hs, map_add, map_add]
  change (fderivWithin ℝ P.Γ P.slab z u v (V z) + P.Γ z u (P.Γ z v (V z))) -
    (fderivWithin ℝ P.Γ P.slab z v u (V z) + P.Γ z v (P.Γ z u (V z))) = _
  abel

/-- The product rule for a combination of the basis F. -/
theorem cov_combination {c : Fin 4 → Event → ℝ} (hc : ∀ e, ContDiffOn ℝ ∞ (c e) P.slab)
    (u : Event) : P.cov (fun w => ∑ e, c e w • mixed P e w) z u =
      ∑ e, (fderivWithin ℝ (c e) P.slab z u • mixed P e z + c e z • P.cov (mixed P e) z u) := by
  have h (e : Fin 4) := (((hc e).differentiableOn (by simp)) z hz).hasFDerivWithinAt.smul
    (((mixed_smooth P e).differentiableOn (by simp)) z hz).hasFDerivWithinAt
  have h' := DFunLike.congr_fun ((HasFDerivWithinAt.fun_sum fun e (_ : e ∈ Finset.univ) =>
    h e).fderivWithin (P.unique z hz)) u
  rw [P.cov_apply]
  refine (congrArg (· + _) h').trans ?_
  rw [map_sum, sum_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [P.cov_apply, map_smul, smul_add]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
  abel

/-- The matrix of `R(∂_μ,∂_ν)` in the basis F. -/
theorem curvature_direction (μ ν d : Fin 4) :
    P.curvature z (direction μ) (direction ν) (mixed P d z) =
      ∑ e, curvatureEntry P μ ν e d z • mixed P e z := by
  have h (μ ν : Fin 4) : P.cov (fun w => P.cov (mixed P d) w (direction ν)) z (direction μ) =
      ∑ e, (part P μ (coefficient P ν e d) z +
        ∑ f, coefficient P μ e f z * coefficient P ν f d z) • mixed P e z := by
    have he : EqOn (fun w => P.cov (mixed P d) w (direction ν))
        (fun w => ∑ e, coefficient P ν e d w • mixed P e w) P.slab :=
      fun w hw => cov_mixed P hw ν d
    have hc : P.cov (fun w => P.cov (mixed P d) w (direction ν)) z (direction μ) =
        P.cov (fun w => ∑ e, coefficient P ν e d w • mixed P e w) z (direction μ) := by
      rw [P.cov_apply, P.cov_apply, fderivWithin_congr he (he hz)]
      exact congrArg (fun v => _ + P.Γ z (direction μ) v) (he hz)
    rw [hc, cov_combination hz fun e => coefficient_smooth P ν e d]
    simp only [cov_mixed P hz, Finset.sum_add_distrib, add_smul, Finset.sum_smul, Finset.smul_sum,
      smul_smul]
    refine congrArg₂ (· + ·) rfl ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => by rw [mul_comm]
  rw [curvature_commutator hz (mixed_smooth P d), h, h, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← sub_smul, curvatureEntry, Finset.sum_sub_distrib]
  congr 1
  ring

end Commutator

end Curvature.Terminal.WindowBounds
