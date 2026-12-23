import Curvature.LowReference.Paths

/-!
# Derivatives of smooth fields on a closed slab

For `st:fd180-8:calculus`. The time derivative and the spatial derivatives of a smooth field on
`[s,b] × ℝ³` are smooth fields and commute. All of them are values of the derivative within the
slab, so they only depend on the field on the slab.
-/

open Filter MeasureTheory Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.LowReference

open Bel (ChartPoint ChartSmooth)
open Connection.Temporal (leaf_smooth space_eq time_has)
open Harmonic (X)
open Sobolev (Gradient axis classicalGradient)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {s b t : ℝ}
  {f g : ChartPoint → V} {z : ChartPoint}

theorem window_unique (hsb : s < b) : UniqueDiffOn ℝ (window s b) :=
  (uniqueDiffOn_Icc hsb).prod uniqueDiffOn_univ

theorem window_closure (hsb : s < b) : window s b ⊆ closure (interior (window s b)) := by
  rw [window, interior_prod_eq, interior_univ, closure_prod_eq, interior_Icc, closure_univ,
    closure_Ioo hsb.ne]

/-! ### Dependence on the slab only -/

theorem timeDerivative_congr (he : EqOn f g (window s b)) :
    EqOn (timeDerivative s b f) (timeDerivative s b g) (window s b) := fun _ hz =>
  derivWithin_congr (fun _ hr => he ⟨hr, mem_univ _⟩) (he hz)

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
theorem slice_congr (he : EqOn f g (window s b)) (ht : t ∈ Icc s b) :
    (fun x : X => f (t,x)) = fun x => g (t,x) := funext fun _ => he ⟨ht, mem_univ _⟩

theorem spacePartial_congr (he : EqOn f g (window s b)) (p : Fin 3) :
    EqOn (spacePartial p f) (spacePartial p g) (window s b) := fun z hz => by
  rw [spacePartial, spacePartial, slice_congr he hz.1]

theorem spaceGradient_congr (he : EqOn f g (window s b)) :
    EqOn (spaceGradient f) (spaceGradient g) (window s b) := fun z hz => by
  rw [spaceGradient, spaceGradient, slice_congr he hz.1]

/-! ### Derivatives within the slab -/

/-- The time derivative at a fixed point of space, one sided at the ends of the interval. -/
theorem time_derivative (hsb : s < b) (hf : ChartSmooth (window s b) f) (ht : t ∈ Icc s b)
    (x : X) : HasDerivWithinAt (fun r => f (r,x)) (timeDerivative s b f (t,x)) (Icc s b) t := by
  have h := time_has (x := x) hf (fun r (hr : r ∈ Icc s b) => ⟨hr, mem_univ _⟩) ht
  rwa [← h.derivWithin (uniqueDiffOn_Icc hsb t ht)] at h

theorem timeDerivative_eq (hsb : s < b) (hf : ChartSmooth (window s b) f)
    (hz : z ∈ window s b) :
    timeDerivative s b f z = fderivWithin ℝ f (window s b) z ((1:ℝ),(0:X)) :=
  (time_has (x := z.2) hf (fun r (hr : r ∈ Icc s b) => ⟨hr, mem_univ _⟩) hz.1).derivWithin
    (uniqueDiffOn_Icc hsb z.1 hz.1)

theorem spacePartial_eq (hf : ChartSmooth (window s b) f) (hz : z ∈ window s b) (p : Fin 3) :
    spacePartial p f z = fderivWithin ℝ f (window s b) z ((0:ℝ),axis p) :=
  space_eq hf (fun _ => ⟨hz.1, mem_univ _⟩) z.2 (axis p)

theorem slice_smooth (hf : ChartSmooth (window s b) f) (ht : t ∈ Icc s b) :
    ContDiff ℝ ∞ fun x : X => f (t,x) := leaf_smooth hf fun _ => ⟨ht, mem_univ _⟩

theorem smooth_time (hsb : s < b) (hf : ChartSmooth (window s b) f) :
    ChartSmooth (window s b) (timeDerivative s b f) :=
  (hf.along (window_unique hsb) (.const _)).congr fun _ hz => timeDerivative_eq hsb hf hz

theorem smooth_partial (hsb : s < b) (hf : ChartSmooth (window s b) f) (p : Fin 3) :
    ChartSmooth (window s b) (spacePartial p f) :=
  (hf.along (window_unique hsb) (.const _)).congr fun _ hz => spacePartial_eq hf hz p

/-- The spatial gradient as a linear function of the derivative within the slab. -/
def gradientMap : (ChartPoint →L[ℝ] V) →L[ℝ] Gradient 3 V :=
  (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => V).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun p => ContinuousLinearMap.apply ℝ V ((0:ℝ),axis p))

theorem spaceGradient_eq (hf : ChartSmooth (window s b) f) (hz : z ∈ window s b) :
    spaceGradient f z = gradientMap (fderivWithin ℝ f (window s b) z) :=
  PiLp.ext fun p => spacePartial_eq hf hz p

theorem smooth_gradient (hsb : s < b) (hf : ChartSmooth (window s b) f) :
    ChartSmooth (window s b) (spaceGradient f) :=
  ((hf.deriv (window_unique hsb)).map gradientMap.contDiff).congr fun _ hz =>
    spaceGradient_eq hf hz

/-! ### Mixed derivatives -/

/-- The derivatives `∂_t` and `D_p` commute on smooth fields, up to both caps. -/
theorem time_partial (hsb : s < b) (hf : ChartSmooth (window s b) f) (hz : z ∈ window s b)
    (p : Fin 3) :
    timeDerivative s b (spacePartial p f) z = spacePartial p (timeDerivative s b f) z := by
  have hu := window_unique hsb
  have hd := (((hf.smoothOn.fderivWithin hu (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)).differentiableOn
    (by simp)) z hz).hasFDerivWithinAt
  have hv (v : ChartPoint) := (hd.clm_apply (hasFDerivWithinAt_const v z _)).fderivWithin (hu z hz)
  have hs := (hf.smoothOn z hz).isSymmSndFDerivWithinAt
    (by simpa using (WithTop.coe_le_coe.mpr le_top : ((2:ℕ∞) : WithTop ℕ∞) ≤ ∞)) hu
      (window_closure hsb hz) hz
  rw [timeDerivative_eq hsb (smooth_partial hsb hf p) hz, spacePartial_eq (smooth_time hsb hf) hz,
    fderivWithin_congr (fun _ hy => spacePartial_eq hf hy p) (spacePartial_eq hf hz p),
    fderivWithin_congr (fun _ hy => timeDerivative_eq hsb hf hy) (timeDerivative_eq hsb hf hz),
    hv, hv]
  simpa using hs ((1:ℝ),(0:X)) ((0:ℝ),axis p)

theorem time_component {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] (hsb : s < b)
    (hf : ChartSmooth (window s b) f) (T : V →L[ℝ] W) (hz : z ∈ window s b) :
    timeDerivative s b (fun y => T (f y)) z = T (timeDerivative s b f z) :=
  (T.hasFDerivAt.comp_hasDerivWithinAt z.1 (time_derivative hsb hf hz.1 z.2)).derivWithin
    (uniqueDiffOn_Icc hsb z.1 hz.1)

theorem time_gradient (hsb : s < b) (hf : ChartSmooth (window s b) f) (hz : z ∈ window s b) :
    timeDerivative s b (spaceGradient f) z = spaceGradient (timeDerivative s b f) z :=
  PiLp.ext fun p => (time_component hsb (smooth_gradient hsb hf)
    (PiLp.proj 2 (fun _ : Fin 3 => V) p : Gradient 3 V →L[ℝ] V) hz).symm.trans
      (time_partial hsb hf hz p)

/-- The iterated time derivatives are the derivatives of the curves over the points of space. -/
theorem time_iterate (k : ℕ) (t : ℝ) (x : X) :
    ((timeDerivative s b)^[k] f) (t,x) =
      iteratedDerivWithin k (fun r => f (r,x)) (Icc s b) t := by
  induction k generalizing f with
  | zero => rw [Function.iterate_zero, id, iteratedDerivWithin_zero]
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih, iteratedDerivWithin_succ']
    rfl

theorem iterate_congr (he : EqOn f g (window s b)) (k : ℕ) :
    EqOn ((timeDerivative s b)^[k] f) ((timeDerivative s b)^[k] g) (window s b) := by
  induction k generalizing f g with
  | zero => exact he
  | succ k ih => exact ih (timeDerivative_congr he)

theorem smooth_iterate (hsb : s < b) (hf : ChartSmooth (window s b) f) (k : ℕ) :
    ChartSmooth (window s b) ((timeDerivative s b)^[k] f) := by
  induction k generalizing f with
  | zero => exact hf
  | succ k ih => exact ih (smooth_time hsb hf)

/-- The jets in time of a spatial derivative are the spatial derivatives of the jets. -/
theorem iterate_partial (hsb : s < b) (hf : ChartSmooth (window s b) f) (p : Fin 3) (k : ℕ) :
    EqOn ((timeDerivative s b)^[k] (spacePartial p f))
      (spacePartial p ((timeDerivative s b)^[k] f)) (window s b) := by
  induction k generalizing f with
  | zero => exact fun _ _ => rfl
  | succ k ih =>
    exact (iterate_congr (fun _ hz => time_partial hsb hf hz p) k).trans (ih (smooth_time hsb hf))

/-! ### Linear operations and constants -/

theorem partial_linear {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (hf : ChartSmooth (window s b) f) (T : V →L[ℝ] W) (hz : z ∈ window s b) (p : Fin 3) :
    spacePartial p (fun y => T (f y)) z = T (spacePartial p f z) := by
  have h := ((slice_smooth hf hz.1).differentiable (by simp) z.2).hasFDerivAt
  exact DFunLike.congr_fun (T.hasFDerivAt.comp z.2 h).fderiv (axis p)

theorem partial_add (hf : ChartSmooth (window s b) f) (hg : ChartSmooth (window s b) g)
    (hz : z ∈ window s b) (p : Fin 3) :
    spacePartial p (fun y => f y + g y) z = spacePartial p f z + spacePartial p g z := by
  have h := ((slice_smooth hf hz.1).differentiable (by simp) z.2).hasFDerivAt
  have h' := ((slice_smooth hg hz.1).differentiable (by simp) z.2).hasFDerivAt
  exact DFunLike.congr_fun (h.add h').fderiv (axis p)

theorem partial_const (c : V) (p : Fin 3) : spacePartial p (fun _ : ChartPoint => c) = 0 :=
  funext fun z => by simp [spacePartial]

end Curvature.LowReference
