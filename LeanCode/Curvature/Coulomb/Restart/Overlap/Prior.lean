import Curvature.Terminal.TemporalInput

/-!
# The product before the endpoint of the old frame

For Corollary `st:coulomb-restart:smooth-family:overlap`. The old frame is given on `[s₀,s_*)`. The
restriction of a normal product to a smaller time interval has the same metric and lapse. It is
maximal if the product is maximal. For a Fermi frame `E` of the product and an orthonormal frame `e`
of the restriction put `U_{ab} = g(E_a,e_b)`. Then `∂_tU = nU(A₀)_rot` with the temporal connection
`A₀` of `e`, since `∂_tg = -2nk` and `E` is Fermi.
-/

open Filter Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology Matrix.Norms.Frobenius
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Coulomb.Overlap

open Connection.Fermi (vector_equation)
open Connection.Temporal (SlabFrame shape shapeTrace)
open Harmonic (X)
open Optical
open Optical.NormalData (Event)
open Terminal (temporalEntry)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

/-- The time interval `[a,s)`. -/
def prior {a s : ℝ} (h : a < s) : Time.Domain where
  carrier := Ico a s
  connected := ordConnected_Ico
  proper := ⟨a, left_mem_Ico.mpr h, (a + s) / 2, ⟨by linarith, by linarith⟩, by linarith⟩

variable {J K : Time.Domain} (P : SlabMetric J) (hK : K.carrier ⊆ J.carrier)

/-- The restriction of a normal product to a smaller time interval. -/
def shorter : SlabMetric K where
  n := P.n
  h := P.h
  smooth_n := Terminal.smooth_mono hK P.smooth_n
  smooth_h := Terminal.smooth_mono hK P.smooth_h
  n_pos hp := P.n_pos ⟨hK hp.1, hp.2⟩
  h_symm hp := P.h_symm ⟨hK hp.1, hp.2⟩
  h_pos hp := P.h_pos ⟨hK hp.1, hp.2⟩

/-- The second form of the slices is that of the whole product. -/
theorem shape_shorter {p : Event} (hp : p ∈ (shorter P hK).slab) :
    shape (shorter P hK) p = shape P p := by
  let Q := shorter P hK
  have h₁ := Terminal.FrameCover.fderiv_shorter (P := P) (Q := Q) hK P.T_slab hp
  have h₂ := Terminal.FrameCover.fderiv_shorter (P := P) (Q := Q) hK P.smooth_metric_ext hp
  have hc : Q.cov P.T p = P.cov P.T p := by
    rw [SlabMetric.cov, SlabMetric.cov, SlabMetric.Γ, SlabMetric.Γ]
    change fderivWithin ℝ P.T Q.slab p + ((ContinuousLinearMap.compL ℝ Event
      (Event →L[ℝ] ℝ) Event (P.metric p).inverse).comp
        (Chart.koszul (fderivWithin ℝ P.metric Q.slab p))).flip (P.T p) = _
    rw [h₁, h₂]
  refine ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => ?_
  exact congrArg (fun L : Event →L[ℝ] Event => -P.metric p (L ((0:ℝ), v)) ((0:ℝ), w)) hc

/-- The restriction of a maximal product is maximal. -/
theorem maximal_shorter (hm : ∀ p ∈ P.slab, shapeTrace P p = 0) :
    ∀ p ∈ (shorter P hK).slab, shapeTrace (shorter P hK) p = 0 := fun p hp => by
  rw [← hm p ⟨hK hp.1, hp.2⟩, shapeTrace, shapeTrace, shape_shorter P hK hp]
  rfl

/-- The algebra of `∂_tU`, with `H = g` and the second form `k` at a point. -/
theorem transition_algebra {H k : Chart.Form X} {u v w : X} {e : Fin 3 → X} {b : Fin 3} {n : ℝ}
    {A₀ : Fin 3 → ℝ} (hn : n ≠ 0) (hx : ∀ w : X, w = ∑ c, H w (e c) • e c)
    (hk : ∀ u v, k u v = k v u) (hB : H w (e b) = n * k u (e b))
    (hs : ∀ c, A₀ c = n⁻¹ * H v (e c) - k (e b) (e c)) :
    -(2 * n) * k u (e b) + H w (e b) + H u v = n * ∑ c, H u (e c) * A₀ c := by
  have h₁ : H u v = ∑ c, H u (e c) * H v (e c) := by
    conv_lhs => rw [hx v]
    rw [map_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  have h₂ : k u (e b) = ∑ c, H u (e c) * k (e b) (e c) := by
    rw [hk]
    conv_lhs => rw [hx u]
    rw [map_sum]
    exact Finset.sum_congr rfl fun c _ => map_smul _ _ _
  have h₃ : n * ∑ c, H u (e c) * A₀ c =
      ∑ c, H u (e c) * H v (e c) - n * ∑ c, H u (e c) * k (e b) (e c) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [hs]
    field_simp
  rw [h₃, ← h₁, ← h₂, hB]
  ring

variable {P hK} {E e : Fin 3 → Event → X}

/-- The equation `∂_tU = nU(A₀)_rot` for the entries `U_{ab} = g(E_a,e_b)`. -/
theorem transition_deriv (hE : ∀ i, Slab.Smooth J.carrier (E i))
    (hF : ∀ i, Leaf.Fermi P (Leaf.lift (E i))) (he : SlabFrame (shorter P hK) e) (r : K) (x : X)
    (a b : Fin 3) : HasDerivWithinAt (fun t => P.h (t,x) (E a (t,x)) (e b (t,x)))
      (P.n (r.val,x) * ∑ c, P.h (r.val,x) (E a (r.val,x)) (e c (r.val,x)) *
        temporalEntry (shorter P hK) e c.succ b.succ (r.val,x)) K.carrier r.val := by
  let Q := shorter P hK
  let r' : J := ⟨r.val, hK r.property⟩
  have hz : (r.val,x) ∈ Q.slab := ⟨r.property, mem_univ _⟩
  let e' : X := fderivWithin ℝ (e b) Q.slab (r.val,x) (1,0)
  let k : Chart.Form X := Leaf.second P r' x
  have h₁ : HasDerivWithinAt (fun t => E a (t,x)) (Leaf.B P r' x (E a (r.val,x))) K.carrier r.val :=
    (vector_equation P hE hF r' x a).mono hK
  have h₂ : HasDerivWithinAt (fun t => P.h (t,x)) (-(2 * P.n (r.val,x)) • k) K.carrier r.val :=
    (Leaf.metric_time P r' x).mono hK
  have h₃ : HasDerivWithinAt (fun t => e b (t,x)) e' K.carrier r.val :=
    SlabMetric.time_derivative (he.smooth b) hz
  refine ((h₂.clm_apply h₁).clm_apply h₃).congr_deriv ?_
  refine transition_algebra (H := P.h (r.val,x)) (k := k) (e := fun c => e c (r.val,x))
    (Q.n_pos hz).ne' ((he.leaf r).expand x) (Leaf.second_symm P r' x) (Leaf.B_pair P r' x _ _)
      fun c => ?_
  have hq : Leaf.second Q r x = Leaf.second P r' x :=
    Terminal.FrameCover.second_shorter hK (fun _ _ => rfl) (fun _ _ => rfl) r x
  have hk : k (e b (r.val,x)) (e c (r.val,x)) =
      -(1/2 * (P.n (r.val,x))⁻¹ * Q.dh (r.val,x) (1,0) (e b (r.val,x)) (e c (r.val,x))) :=
    (congrArg (fun q : Chart.Form X => q (e b (r.val,x)) (e c (r.val,x))) hq).symm.trans
      (Leaf.second_eq Q r x _ _)
  rw [hk]
  refine (Q.field_pair hz (he.smooth b) _).trans ?_
  change (P.n (r.val,x))⁻¹ * P.h (r.val,x) e' (e c (r.val,x)) + _ - _ * 0 = _
  rw [mul_zero, sub_zero, sub_neg_eq_add]
  rfl

end Curvature.Coulomb.Overlap
