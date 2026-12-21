import Curvature.Einstein.Filled.Ordered.Directions
import Curvature.Einstein.State.Pair

/-!
# Square sums for full ordered derivative arrays

For Lemma 27.55 the norms are Euclidean in both the symmetric entries
and the derivative slots. In particular the 4ⁱ words cost 2ⁱ, without
a further loss from the entries or from lower-order jets.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.Einstein.Filled.Ordered

open Sobolev (axis Hs indices)
open Weighted (degree MemSobolev)
open Iteration (Domain Curve timeJet jets size)
open Reduction (State E)

variable {a t : ℝ} {Ω : Set X} {g : X → Sym 4} {U : Iteration.Field State} {i : ℕ}
    {I : Set ℝ} {v : Iteration.Field (Array i)}

def place (w : Word i) : E →L[ℝ] Array i :=
  LinearMap.toContinuousLinearMap {
    toFun := PiLp.single 2 (β := fun _ : Word i => E) w
    map_add' := by
      intro u v
      ext1 j
      simp only [PiLp.single_apply,PiLp.add_apply]
      split <;> simp
    map_smul' := by
      intro c u
      ext1 j
      simp only [PiLp.single_apply,PiLp.smul_apply,RingHom.id_apply]
      split <;> simp }

def project (w : Word i) : Array i →L[ℝ] E :=
  PiLp.proj 2 (fun _ : Word i => E) w

set_option synthInstance.maxHeartbeats 100000 in
theorem curve_array (h : ∀ w, Curve I ⊤ (fun s x => v s x w)) : Curve I ⊤ v := by
  refine (Curve.sum (V := Array i) (f := fun w s x => place (i := i) w (v s x w))
    (Finset.univ : Finset (Word i))
    (fun w _ => Curve.linear (V := E) (W := Array i) (h w) (place (i := i) w))).congr ?_
  intro s _ x
  apply PiLp.ext
  intro j
  change project j (∑ w, place w (v s x w)) = v s x j
  rw [map_sum,Finset.sum_eq_single j]
  · change PiLp.single 2 (β := fun _ : Word i => E) j (v s x j) j = _
    simp
  · intro w _ hw
    change PiLp.single 2 (β := fun _ : Word i => E) w (v s x w) j = _
    simp [hw.symm]
  · simp

theorem two_square {f : Domain → Array i} (hf : MemLp f 2) :
    (eLpNorm f 2 volume).toReal ^ 2 = ∑ w : Word i,
      (eLpNorm (fun x => f x w) 2 volume).toReal ^ 2 := by
  have hw (w : Word i) : MemLp (fun x => f x w) 2 := hf.eval_piLp w
  rw [Sobolev.eLpNorm_two_sq hf]
  simp_rw [Sobolev.eLpNorm_two_sq (hw _),PiLp.norm_sq_eq_of_L2]
  exact integral_finsetSum _ fun w _ =>
    (memLp_two_iff_integrable_sq_norm (hw w).1).mp (hw w)

set_option synthInstance.maxHeartbeats 100000 in
theorem size_array (h : ∀ w, Curve I ⊤ (fun s x => v s x w)) (m : ℕ) (ht : t ∈ I) :
    size m (v t) ^ 2 = ∑ w, size m (fun x => v t x w) ^ 2 := by
  have hv := curve_array h
  have hs (w : Word i) := (h w).size_sq_classical m ht
  simp only [hv.size_sq_classical m ht,hs]
  rw [Finset.sum_comm (s := Finset.univ)]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [two_square (hv.memLp_jet α ht)]
  refine Finset.sum_congr rfl fun w _ => ?_
  have he := Iteration.jets_linear (V := Array i) (W := E) (u := v) (project (i := i) w) α (hv.smooth ht)
  exact congrArg (fun z => (eLpNorm z 2 volume).toReal ^ 2) he.symm

theorem row_size (U : Domain → State) (m : ℕ) (j : Fin 4) (hm : MemSobolev ⊤ m U) :
    size m (Reduction.row j ∘ U) ≤ size m U := by
  apply ENNReal.toReal_mono hm.2.ne
  apply Tame.projected_norm hm
  exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x =>
    (Reduction.row_le j x).trans_eq (one_mul _).symm

theorem jet_size (hu : Curve I ⊤ U) (m : ℕ) (β : Weighted.Index) (ht : t ∈ I) :
    size m (jets β U t) ≤ size (m+degree β) (U t) := by
  apply ENNReal.toReal_mono (hu.memSobolev _ ht).2.ne
  rw [jets,Mixed.derivs_axis]
  exact Extension.Classical.Boundary.unweighted_partial (hu.smooth ht) m rfl

theorem array_bound (ha : 0 < a) (ho : IsOpen Ω) (hg : ContDiffOn ℝ ∞ g Ω)
    (hΩ : ∀ s ∈ Icc (-a) a, ∀ x, point s x ∈ Ω)
    (he : ∀ s ∈ Icc (-a) a, ∀ x, StateEquation.state g (point s x) = U s x)
    (hu : Curve (Icc (-a) a) ⊤ U) (hi : 1 ≤ i) (m : ℕ)
    {B : ℝ} (hb : 0 ≤ B)
    (h : ∀ k : ℕ, k ≤ i-1 → ∀ s ∈ Icc (-a) a,
      size (m+i-1-k) (timeJet a k U s) ≤ B) :
    Curve (Icc (-a) a) ⊤ (array i g) ∧
    ∀ t ∈ Icc (-a) a, size m (array i g t) ≤ 2^i * B := by
  have hc (w : Word i) :
      Curve (Icc (-a) a) ⊤ (fun t x => array i g t x w) ∧
      ∀ t ∈ Icc (-a) a, size m (fun x => array i g t x w) ≤ B := by
    obtain ⟨k,β,j,hk,hw⟩ := component ha ho hg hΩ he hu hi w
    have hz := hu.timeJet_curve ha k
    have hy := hz.takeJet β
    refine ⟨(hy.linear (Reduction.row j)).congr (fun t ht x => (hw t ht x).symm),fun t ht => ?_⟩
    rw [show (fun x => array i g t x w) = Reduction.row j ∘ jets β (timeJet a k U) t from
      funext (hw t ht)]
    refine (row_size _ _ _ (hy.memSobolev m ht)).trans ((jet_size hz m β ht).trans ?_)
    rw [show m + degree β = m+i-1-k from by omega]
    exact h k (by omega) t ht
  have h₀ : ∀ w, Curve (Icc (-a) a) ⊤ (fun s x => array i g s x w) := fun w => (hc w).1
  refine ⟨curve_array h₀,fun t ht => le_of_sq_le_sq ?_ (by positivity)⟩
  rw [size_array h₀ m ht,mul_pow,← pow_mul,mul_comm i 2,pow_mul,
    show (2:ℝ)^2 = 4 by norm_num]
  refine (Finset.sum_le_sum (s := Finset.univ) (fun w _ =>
    pow_le_pow_left₀ (Iteration.size_nonneg _ _) ((hc w).2 t ht) 2)).trans_eq ?_
  simp [Word]

end Curvature.Einstein.Filled.Ordered
