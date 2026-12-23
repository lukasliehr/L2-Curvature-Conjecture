import Curvature.Optical.Lapse.Potential.Low
import Curvature.ProductSlab.SliceHessian
import Curvature.Recovery.Entry.Basic
import Curvature.Recovery.Order.EllipticSource

/-!
# The equation for the curl remainder on the leaves

The source formula of `st:a20-reference-potential:remainder`. On every leaf the remainder
`E₀ = A - curl B` of the potential datum has the Laplacian given by the fixed contractions of
`st:a25-spatial-recovery:identity`, evaluated with mixed internal indices and with the first
internal index lowered afterwards. Raising an index with the constant matrix commutes with the
Laplacian of the leaf and with the alternating curl.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff ENNReal Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Optical.Lapse

open Bel (ChartPoint)
open Connection (Level Mat Setting lower sign sign_mul)
open Harmonic (X laplacian)
open NormalizedPhase.Interval
open Recovery (curlA curlError curlError_smooth lapField matrices)
open Strategy (Pair)
open WeylArray (epsilon)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

/-! ### The equation on the slab -/

section Setting

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
  (C : Setting I g t) {K N : Type*} [TopologicalSpace K] [TopologicalSpace N] [ChartedSpace K N]
  {J : ModelWithCorners ℝ Harmonic.X K} [IsManifold J ∞ N] {s : ℝ} {j : N → M}

/-- The explicit source in the values on the slab. -/
theorem curlError_source (L : Level I J t s j) {B : Fin 3 → M → Mat} (hv : C.metric.Vacuum)
    (hc : C.Coulomb) (hB : ∀ l u v, SmoothScalar I fun p => B l p u v)
    (he : ∀ l u v x, C.lap (fun p => B l p u v) (j x) = -curlA C l (j x) u v)
    (a : Fin 3 × Fin 4 × Fin 4) (x : N) :
    lapField C (curlError C B) (j x) a =
      Recovery.SpatialSource.Values.source a (Recovery.Elliptic.valuesAt C B (j x)).spatial := by
  rw [Recovery.Elliptic.spatial_valuesAt L hB x]
  refine .trans ?_ (Recovery.SpatialSource.laplacian_source C L
    (fun l u v => (hB l u v).comp L.extension) hv hc (fun l u v y => ?_) a x)
  · refine (C.lap_leaf L (curlError_smooth C hB a) x).trans
      (congrArg (fun f => C.laplacian L f x) (funext fun y => ?_))
    refine congrArg (C.A a.1.succ (j y) a.2.1 a.2.2 - ·) (Finset.sum_congr rfl fun p _ =>
      Finset.sum_congr rfl fun l _ => congrArg (epsilon a.1 p l * ·) ?_)
    exact (C.leaf_directional L (hB l a.2.1 a.2.2) p y).symm
  · exact neg_eq_iff_eq_neg.mpr ((C.lap_leaf L (hB l u v) y).symm.trans (he l u v y))

end Setting

namespace Framed

variable {s : ℝ} (G : Framed s)

/-- The values of `A`, `𝐑`, `dA`, `dU` and `d²U` at a point of the slab, with mixed internal
indices. The first index of `d²U` is the outer derivative. -/
def sourceValues (U : Fin 3 → ChartPoint → Mat) (z : ChartPoint) :
    Recovery.SpatialSource.Values where
  A a := G.A a.1.succ z a.2.1 a.2.2
  R a := G.F (a.1.1,a.1.2,a.2.1,a.2.2) z
  dA a := G.ds (fun y => G.A a.2.1.succ y a.2.2.1 a.2.2.2) a.1 z
  dB a := G.ds (fun y => U a.2.1 y a.2.2.1 a.2.2.2) a.1 z
  ddB a := G.ds (G.ds (fun y => U a.2.1 y a.2.2.1 a.2.2.2) (a.1 1)) (a.1 0) z

variable {G} {hm : G.Maximal} {U : Fin 3 → ChartPoint → Mat}
  (hU : ∀ l α β, ContDiffOn ℝ ∞ (fun z => U l z α β) (slab s))
include hU

/-- The values on the manifold with time faces are the ones in Cartesian coordinates. -/
theorem setting_sourceValues (q : G.times × Angular.Space) :
    (Recovery.Elliptic.valuesAt (setting hm) (fun l p => U l (incl p)) q).spatial =
      G.sourceValues U (incl q) := by
  have hA (l : Fin 3) (α β : Fin 4) : (fun p => (setting hm).A l.succ p α β) =
      (fun z => G.A l.succ z α β) ∘ incl := funext fun p => by
    rw [setting_A]
    rfl
  have h₁ : (Recovery.Elliptic.valuesAt (setting hm) (fun l p => U l (incl p)) q).A =
      (G.sourceValues U (incl q)).A := funext fun a => congrFun (hA a.1 a.2.1 a.2.2) q
  have h₂ : (Recovery.Elliptic.valuesAt (setting hm) (fun l p => U l (incl p)) q).R =
      (G.sourceValues U (incl q)).R := funext fun a =>
    setting_F q (a.1.1,a.1.2,a.2.1,a.2.2)
  have h₃ : (Recovery.Elliptic.valuesAt (setting hm) (fun l p => U l (incl p)) q).dA =
      (G.sourceValues U (incl q)).dA := funext fun a => by
    refine Eq.trans (congrArg (fun f => (setting hm).d f q a.1) (hA a.2.1 a.2.2.1 a.2.2.2)) ?_
    exact setting_ds q (G.A_smooth _ _ _) a.1
  have h₄ : (Recovery.Elliptic.valuesAt (setting hm) (fun l p => U l (incl p)) q).dB =
      (G.sourceValues U (incl q)).dB := funext fun a =>
    setting_ds q (hU a.2.1 a.2.2.1 a.2.2.2) a.1
  have h₅ : (Recovery.Elliptic.valuesAt (setting hm) (fun l p => U l (incl p)) q).ddB =
      (G.sourceValues U (incl q)).ddB := funext fun a => by
    refine (Recovery.jet_apply (setting hm) 2 q a.1 a.2).trans ?_
    rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
    have h (p : G.times × Angular.Space) :
        (setting hm).d (fun p => U a.2.1 (incl p) a.2.2.1 a.2.2.2) p (a.1 1) =
          G.ds (fun y => U a.2.1 y a.2.2.1 a.2.2.2) (a.1 1) (incl p) :=
      setting_ds p (hU a.2.1 a.2.2.1 a.2.2.2) (a.1 1)
    change (setting hm).d (fun p => (setting hm).d
      (fun p => U a.2.1 (incl p) a.2.2.1 a.2.2.2) p (a.1 1)) q (a.1 0) = _
    rw [show (fun p => (setting hm).d (fun p => U a.2.1 (incl p) a.2.2.1 a.2.2.2) p (a.1 1)) =
      G.ds (fun y => U a.2.1 y a.2.2.1 a.2.2.2) (a.1 1) ∘ incl from funext h]
    exact setting_ds q (G.ds_smooth (hU a.2.1 a.2.2.1 a.2.2.2) (a.1 1)) (a.1 0)
  rw [Recovery.Elliptic.Values.spatial, h₁, h₂, h₃, h₄, h₅]

end Framed

/-! ### The remainder of the potential datum -/

namespace PotentialData

variable {P : PotentialParameters} {S m : ℝ} (D : PotentialData P S m)

/-- The entry `(α,β)` of the matrix `E₀,ᵢ = Aᵢ - (curl B)ᵢ` with both internal indices lowered. -/
def curlError (i : Fin 3) (α β : Fin 4) (z : ChartPoint) : ℝ :=
  D.conn i.succ α β z - ∑ p, ∑ l, epsilon i p l * D.ds (fun y => D.B l y α β) p z

/-- The potential with mixed internal indices, `𝗆⁻¹ B`. -/
def mixedPotential (l : Fin 3) (z : ChartPoint) : Mat := lower (D.B l z)

/-- The eighteen independent entries of `E₀ = A - curl B`. -/
def remainder (a : Fin 3 × Pair) (z : ChartPoint) : ℝ :=
  D.pairs a z - curlArray (D.d D.potentials) a z

theorem remainder_entry (a : Fin 3 × Pair) :
    D.remainder a = D.curlError a.1 a.2.val.1 a.2.val.2 := rfl

theorem curlError_smooth (i : Fin 3) (α β : Fin 4) :
    ContDiffOn ℝ ∞ (D.curlError i α β) (slab S) :=
  (D.conn_smooth _ _ _).sub (.sum fun p _ => .sum fun l _ =>
    contDiffOn_const.mul (D.ds_smooth (D.smooth_B l α β) p))

theorem mixedPotential_smooth (l : Fin 3) (α β : Fin 4) :
    ContDiffOn ℝ ∞ (fun z => D.mixedPotential l z α β) (slab S) :=
  contDiffOn_const.mul (D.smooth_B l α β)

section Setting

/-- The point `(t,x)` of the manifold `[0,S] × ℝ³`. -/
private abbrev point {t : ℝ} (ht : t ∈ Icc 0 S) (x : X) : D.times × Angular.Space := (⟨t,ht⟩,x)

omit D in
private theorem scale_lap (G : Framed S) {f : ChartPoint → ℝ} (hf : ContDiffOn ℝ ∞ f (slab S))
    {z : ChartPoint} (hz : z ∈ slab S) (c : ℝ) : G.lap (fun y => c * f y) z = c * G.lap f z := by
  have h (l : Fin 3) : G.ds (G.ds (fun y => c * f y) l) l z = c * G.ds (G.ds f l) l z :=
    (G.ds_congr hz (fun y hy => G.ds_const_mul hf hy c l) l).trans
      (G.ds_const_mul (G.ds_smooth hf l) hz c l)
  rw [Framed.lap, Framed.lap, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [h, G.ds_const_mul hf hz]
  ring

/-- The curl of the connection with mixed indices is the raised lowered curl. -/
theorem setting_curlA (l : Fin 3) (α β : Fin 4) (q : D.times × Angular.Space) :
    curlA (Framed.setting D.maximal) l q α β = sign α * D.loweredCurl l (incl q) α β := by
  refine (congrFun (congrFun (Recovery.matrices_curlA (Framed.setting D.maximal)) q)
    (l,α,β)).trans ?_
  change _ = sign α * ∑ p, ∑ j, epsilon l p j * D.ds (D.conn j.succ α β) p (incl q)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h₁ : (fun q => Recovery.matrices (Framed.setting D.maximal).spatialA q (j,α,β)) =
      (fun z => sign α * D.conn j.succ α β z) ∘ incl := funext fun q => by
    refine Eq.trans ?_ (D.entry_sign j.succ α β (incl q))
    exact congrFun (congrFun (Framed.setting_A (hm := D.maximal) j.succ q) α) β
  rw [h₁, Framed.setting_ds q (contDiffOn_const.mul (D.conn_smooth _ _ _)),
    D.ds_const_mul (D.conn_smooth _ _ _) (Framed.incl_slab q)]
  ring

/-- The remainder with mixed indices on the manifold. -/
theorem setting_curlError (i : Fin 3) (α β : Fin 4) :
    (fun q => Recovery.curlError (Framed.setting D.maximal)
      (fun l p => D.mixedPotential l (incl p)) q (i,α,β)) =
        (fun z => sign α * D.curlError i α β z) ∘ incl := funext fun q => by
  change (Framed.setting D.maximal).A i.succ q α β - ∑ p, ∑ l, epsilon i p l *
    (Framed.setting D.maximal).d (fun q => D.mixedPotential l (incl q) α β) q p =
      sign α * (_ - _)
  rw [Framed.setting_A, D.entry_sign, mul_sub, Finset.mul_sum]
  refine congrArg _ (Finset.sum_congr rfl fun p _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  have h₁ : (Framed.setting D.maximal).d (fun q => D.mixedPotential l (incl q) α β) q p =
      D.ds (fun y => D.mixedPotential l y α β) p (incl q) :=
    Framed.setting_ds q (D.mixedPotential_smooth l α β) p
  have h₂ : D.ds (fun y => D.mixedPotential l y α β) p (incl q) =
      sign α * D.ds (fun y => D.B l y α β) p (incl q) :=
    D.ds_const_mul (D.smooth_B l α β) (Framed.incl_slab q) (sign α) p
  rw [h₁, h₂]
  ring

/-- On every leaf `Δ_g E₀` is the lowered value of the fixed contractions of
`st:a25-spatial-recovery:identity` at the mixed arrays. -/
theorem laplacian_curlError {t : ℝ} (ht : t ∈ Icc 0 S) (x : X) (i : Fin 3) (α β : Fin 4) :
    laplacian (D.leaf_riemannian ht) (fun y => D.curlError i α β (t,y)) x =
      sign α * Recovery.SpatialSource.Values.source (i,α,β)
        (D.sourceValues D.mixedPotential (t,x)) := by
  have hs (y : X) : (t,y) ∈ slab S := ⟨ht,mem_univ y⟩
  have he (l : Fin 3) (u v : Fin 4) (y : X) : (Framed.setting D.maximal).lap
      (fun p => D.mixedPotential l (incl p) u v) (D.point ht y) =
        -curlA (Framed.setting D.maximal) l (D.point ht y) u v := by
    have h₁ := Framed.setting_lap (hm := D.maximal) (D.mixedPotential_smooth l u v) (D.point ht y)
    have h₂ := scale_lap D.toFramed (D.smooth_B l u v) (hs y) (sign u)
    have h₃ := D.pointwise ht y l u v
    rw [D.lap_leaf (D.smooth_B l u v) ht] at h₃
    refine h₁.trans (h₂.trans ?_)
    rw [setting_curlA, neg_eq_iff_eq_neg.mp h₃, mul_neg]
    rfl
  have h : lapField (Framed.setting D.maximal) (Recovery.curlError (Framed.setting D.maximal)
      fun l p => D.mixedPotential l (incl p)) (D.point ht x) (i,α,β) =
        Recovery.SpatialSource.Values.source (i,α,β) (Recovery.Elliptic.valuesAt
          (Framed.setting D.maximal) (fun l p => D.mixedPotential l (incl p))
            (D.point ht x)).spatial :=
    curlError_source (Framed.setting D.maximal) (ProductSlab.slice_level (J := D.times) ⟨t,ht⟩)
      (Framed.setting_vacuum (hm := D.maximal) D.vacuum) (Framed.setting_coulomb.mpr D.coulomb)
      (fun l u v => Framed.setting_smooth (D.mixedPotential_smooth l u v)) he (i,α,β) x
  rw [Framed.setting_sourceValues D.mixedPotential_smooth, Recovery.lapField,
    setting_curlError] at h
  have h₁ := Framed.setting_lap (hm := D.maximal)
    (contDiffOn_const.mul (D.curlError_smooth i α β) (f := fun _ => sign α)) (D.point ht x)
  have h₂ := scale_lap D.toFramed (D.curlError_smooth i α β) (hs x) (sign α)
  have h₃ : sign α * D.lap (D.curlError i α β) (t,x) =
      Recovery.SpatialSource.Values.source (i,α,β) (D.sourceValues D.mixedPotential (t,x)) :=
    h₂.symm.trans (h₁.symm.trans h)
  rw [D.lap_leaf (D.curlError_smooth i α β) ht, ← h₃, ← mul_assoc, sign_mul, one_mul]

end Setting

end PotentialData

end Curvature.Optical.Lapse
