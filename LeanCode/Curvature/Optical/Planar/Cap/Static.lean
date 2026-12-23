import Curvature.Optical.Planar.Besov
import Curvature.Optical.Planar.Scalarization

/-!
# Planar norms on the initial slice

Lemma `st:fd115-3:cap`. The data of one slice are kept constant in time on `[0,1]×ℝ²`, with the
zero time connection. This family satisfies the planar setting: fields which do not depend on time
have zero time derivative, and each mixed time supremum is the value of the coefficient. Its leaf
at every time consists of the prescribed data, so the fixed-time estimates apply to them.
-/

open Filter MeasureTheory Set Module TopologicalSpace
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Optical.Planar.Cap

open Bands (fixedHeat fixedRealFourier comparisonCost)
open Heat (Profiles)
open Sharp (X slab time xt Cutoff)
open Sharp.Frame (Leaf SlabField ListSpace frameLength basis components frameFactor)
open Sharp.Frame.SlabField (vector coordinate)
open Sobolev (L2Class Hs)
open scoped Sharp.Frame.Leaf

variable {K s t : ℝ} {p q : ℕ}

set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 800000

/-! ### Fields constant in time -/

/-- With zero time connection a field constant in time is parallel in time. -/
theorem still_Dt (F : X → Tensor X p q) (I : Set ℝ) (z : Base) :
    SectionCurl.Dt I (fun _ => (0 : X →L[ℝ] X)) (fun z => F z.2) z = 0 := by
  rw [SectionCurl.Dt]
  refine (LinearEquiv.map_eq_zero_iff _).mpr (funext fun ij => ?_)
  rw [Tensor.covar_apply]
  simp [Tensor.frameMatrix_apply]

theorem time_univ : time 1 univ = 1 := by rw [Sharp.time_mass,ENNReal.ofReal_one]

/-- On the unit time interval the supremum norm of a field constant in time is its slice norm. -/
theorem still_sup {f : X → ℝ} (hf : AEStronglyMeasurable f volume) :
    eLpNorm (fun z : Base => f z.2) ⊤ (slab 1) = eLpNorm f ⊤ volume := by
  haveI : IsProbabilityMeasure (time 1) := ⟨time_univ⟩
  exact eLpNorm_comp_measurePreserving (g := f) (f := Prod.snd) hf
    (measurePreserving_snd (μ := time 1) (ν := (volume : Measure X)))

/-- A mixed time supremum of a field constant in time is its slice norm. -/
theorem still_mixed (f : X → ℝ) (p : ℝ≥0∞) :
    xt 1 p ⊤ (fun z : Base => f z.2) = eLpNorm f p volume := by
  have h (x : X) : eLpNorm (fun _ : ℝ => f x) ⊤ (time 1) = ‖f x‖ₑ := by
    rw [eLpNorm_const _ ENNReal.top_ne_zero fun h => by simpa [h] using time_univ,time_univ]
    simp
  rw [xt]
  exact eLpNorm_congr_enorm_ae (.of_forall fun x => by rw [h,enorm_eq_self])

/-! ### The data of one slice -/

section Data

variable (L : Leaf K)

/-- The fibre length of a field at one time, in components of the orthonormal frame. -/
def sliceLength (F : X → Tensor X p q) (x : X) : ℝ := ‖components (L.e x) p q (F x)‖

/-- The spatial terms of (P4) for the coordinate vectors: their lengths in `L^∞` and the lengths of
their covariant derivatives in `L²(dx)`. -/
def coordinateSize : ℝ≥0∞ := ∑ i : Fin 2,
  (eLpNorm (sliceLength L fun x => coordinate i ((0:ℝ),x)) ⊤ volume +
    eLpNorm (sliceLength L (Sharp.Frame.spatialGradient L.P fun x => coordinate i ((0:ℝ),x))) 2
      volume)

/-- The derivatives of the initial scalars `γ₀(Z_a,e_b)` in `L²(dx)`. -/
def multiplierSize : ℝ≥0∞ := ∑ i : Fin 2, ∑ j : Fin 2,
  eLpNorm (fderiv ℝ fun x => L.P.g x (basis i) (L.e x j)) 2 volume

/-- The spatial parts of (P4) for a smooth metric and a smooth orthonormal frame. The spatial parts
of (P1) and (P3) belong to the leaf. -/
structure Bounds : Prop where
  density : L.density
  vectors : coordinateSize L ≤ ENNReal.ofReal K
  initial : multiplierSize L ≤ ENNReal.ofReal K

/-- The static family over the data of one slice, with time length one and zero connection. -/
def static : Geometry K 1 where
  time := ⟨one_pos,le_rfl⟩
  P _ := L.P
  metric := L.P.smooth.contDiffOn.comp contDiffOn_snd fun _ _ => mem_univ _
  B _ := 0
  connection := contDiffOn_const
  compatible t _ x v w := by
    simpa using hasDerivWithinAt_const t (Icc (0:ℝ) 1) (L.P.g x v w)
  e _ := L.e
  smooth i := (L.smooth i).contDiffOn.comp contDiffOn_snd fun _ _ => mem_univ _
  ortho _ _ := L.ortho
  parallel z _ i := still_Dt (fun x => (Tensor.vectorEquiv X).symm (L.e x i)) _ z
  bound := by
    refine le_trans (le_of_eq (eLpNorm_congr_enorm_ae (.of_forall fun x => ?_))) L.bound
    rw [biSup_const (nonempty_Icc.mpr zero_le_one),enorm_eq_self]
    exact (Real.enorm_of_nonneg (Real.sqrt_nonneg _)).symm

/-- Every leaf of the static family consists of the prescribed data. -/
theorem static_leaf (ht : t ∈ Icc (0:ℝ) 1) : (static L).leaf t ht = L := rfl

private theorem static_length (F : X → Tensor X p q) :
    (static L).magnitude (fun z => F z.2) = fun z => sliceLength L F z.2 := rfl

private theorem static_vector (i : Fin 2) :
    eLpNorm ((static L).magnitude (coordinate i)) ⊤ (slab 1) =
      eLpNorm (sliceLength L fun x => coordinate i ((0:ℝ),x)) ⊤ volume := by
  have hc := (static L).magnitude_continuous (Sharp.Frame.SlabField.smooth_coordinate i)
  have hm : Continuous (sliceLength L fun x => coordinate i ((0:ℝ),x)) :=
    hc.comp_continuous (f := fun x : X => ((0:ℝ),x)) (by fun_prop) fun x =>
      ⟨left_mem_Icc.mpr zero_le_one,mem_univ _⟩
  exact (congrArg (fun f => eLpNorm f ⊤ (slab 1))
    (static_length L fun x => coordinate i ((0:ℝ),x))).trans (still_sup hm.aestronglyMeasurable)

private theorem static_gradient (i : Fin 2) :
    xt 1 2 ⊤ ((static L).magnitude fun z => Sharp.Frame.spatialGradient ((static L).P z.1)
      (fun y => coordinate i (z.1,y)) z.2) = eLpNorm (sliceLength L
        (Sharp.Frame.spatialGradient L.P fun x => coordinate i ((0:ℝ),x))) 2 volume :=
  (congrArg (xt 1 2 ⊤) (static_length L (Sharp.Frame.spatialGradient L.P
    fun x => coordinate i ((0:ℝ),x)))).trans (still_mixed _ 2)

private theorem static_time (i : Fin 2) :
    xt 1 2 ⊤ ((static L).magnitude ((static L).Dt (coordinate i))) = 0 := by
  have h : (static L).magnitude ((static L).Dt (coordinate i)) = fun _ => 0 := by
    funext z
    have hz : (static L).Dt (coordinate i) z = 0 :=
      still_Dt (fun x => coordinate i ((0:ℝ),x)) _ z
    change ‖components _ _ _ _‖ = 0
    rw [hz,map_zero,norm_zero]
  rw [h]
  exact (still_mixed (fun _ : X => (0:ℝ)) 2).trans (by simp)

/-- The static family satisfies all coordinate bounds of the planar setting. -/
theorem static_coordinates (h : Bounds L) : (static L).Coordinates := by
  refine ⟨fun _ _ => h.density,?_,h.initial⟩
  refine le_trans (le_of_eq ?_) h.vectors
  rw [Geometry.coordSize,coordinateSize]
  exact Finset.sum_congr rfl fun i _ => by
    rw [static_vector,static_gradient,static_time,add_zero]

/-- The fixed-time estimates for the data of one slice: the scalarization estimates at the orders
zero, one and `s`, with the formula for the weak derivatives, and the comparison of the heat and
Fourier Besov norms. The spaces, operators and measures are those of the leaf. -/
theorem slice_norms (h : Bounds L) (r : ℕ) (hs : s ∈ Ioo (0:ℝ) 1) (p : Profiles) (C : Cutoff) :
    (0 < firstCost K r ∧ 0 < frameFactor K r s ∧
      (∀ u : L.Pivot r, (√K)⁻¹ * ‖u‖ ≤ ‖L.read r u‖ ∧ ‖L.read r u‖ ≤ √K * ‖u‖) ∧
      (∀ u : L.Space r, ‖L.weakGradient u‖ ≤ firstCost K r *
        (Scalarization.dxGradient L u + dxNorm L.P (L.include₁ r u))) ∧
      (∀ v : Hs.realSpace 1 2 (ListSpace r), Scalarization.dxGradient L ((L.read₁ r).symm v) ≤
        firstCost K r * (‖Sharp.Frame.Physical.grad v‖ + ‖Hs.realPhysical zero_le_one v‖)) ∧
      (∀ u : L.Space r,
        Sobolev.HasWeakGradient ⊤ (L.read r (L.include₁ r u)) (L.weakGradient u)) ∧
      ∀ (u : L.Pivot r) (v : L2Class 2 (ListSpace r)),
        Sharp.Euclidean.realSize s (L.read r u) ≤
          ENNReal.ofReal (frameFactor K r s) * (L.pair r).size s u ∧
        (L.pair r).size s ((L.read r).symm v) ≤
          ENNReal.ofReal (frameFactor K r s) * Sharp.Euclidean.realSize s v) ∧
    1 ≤ comparisonCost K r p ∧
    ∀ x : L.Pivot r,
      (ENNReal.ofReal (comparisonCost K r p))⁻¹ * fixedHeat p L x ≤
          fixedRealFourier C (L.read r x) ∧
        fixedRealFourier C (L.read r x) ≤
          ENNReal.ofReal (comparisonCost K r p) * fixedHeat p L x := by
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := left_mem_Icc.mpr zero_le_one
  have hc := static_coordinates L h
  refine ⟨(static L).scalarization h0 r hs,Bands.comparisonCost_ge_one p L.P.one_le r,?_⟩
  exact Besov.leaf p C (static L) hc.density ⟨0,h0⟩

end Data

end Curvature.Optical.Planar.Cap
