import Curvature.Registration.Scalar.Line
import Curvature.Registration.Scalar.Along
import Curvature.Registration.Scalar.Flow

/-!
# Uniqueness along a single registration line

In `sc:registration:scalar-existence`, a fixed spatial chart provides
a frame on the full real time interval. Testing the covariant equation
on the four frame vectors gives the operator differential equation,
including differentiability of the operator. Thus the closed-interval
uniqueness result applies on each subsegment, from either end.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Registration.Scalar

open Harmonic (X)

private theorem operator_derivative {K : ℝ → Lin} {D : Lin} {U : Set ℝ} {s : ℝ}
    (h : ∀ u, HasDerivWithinAt (fun r => K r u) (D u) U s) :
    HasDerivWithinAt K D U s := by
  let b := Module.finBasis ℝ Domain
  let C := fun i => ContinuousLinearMap.smulRightL ℝ Domain Target
    (b.coord i).toContinuousLinearMap
  have he (L : Lin) : ∑ i, C i (L (b i)) = L := by
    apply ContinuousLinearMap.ext
    intro u
    rw [sum_apply]
    change ∑ i, b.repr u i • L (b i) = L u
    simpa only [map_sum,map_smul] using congrArg L (b.sum_repr u)
  have hc : HasDerivWithinAt (fun r => ∑ i, C i (K r (b i))) (∑ i, C i (D (b i))) U s :=
    HasDerivWithinAt.fun_sum fun i _ =>
      (C i).hasFDerivAt.comp_hasDerivWithinAt s (h (b i))
  simpa only [he] using hc

local notation "S" => 𝓘(ℝ,X)
variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace X N]
    {I : ModelWithCorners ℝ E H} {g : BilinearField I M} {J : Time.Domain}
    {t : M → ℝ} {F : ℝ × N → M} {χ : OpenPartialHomeomorph N X} {s : ℝ} {x : N}
    [FiniteDimensional ℝ E] [IsManifold I ∞ M] [IsManifold S ∞ N]
    (P : NormalLapse.Product (V := X) I g J t F)
    {Y Y' : ℝ → Target} {L L' : ∀ r : ℝ, TangentSpace I (F (r,x)) →L[ℝ] Target}
    {A : Target → Target} {B : Target → Target →L[ℝ] Target →L[ℝ] Target}

section Coordinate

variable (hχ : χ ∈ maximalAtlas S ∞ N) (hx : x ∈ χ.source) {U : Set ℝ} (hU : U ⊆ J.carrier)
    (hs : s ∈ U) (hu : UniqueDiffWithinAt ℝ U s)

include hχ hx hU hs hu

theorem LinearAt.components {v : Target}
    (h : LinearAt P.metric.toSmoothMetric (fun r => F (r,x)) Y L B v U s) :
    HasDerivWithinAt (fun r => (L r).comp (frame I g t F χ r x))
      (((L s).comp (frame I g t F χ s x)).comp (connection I g F J t χ (s,χ x)) -
       (B (Y s) v).comp ((L s).comp (frame I g t F χ s x))) U s := by
  apply operator_derivative
  intro u
  have hd := h (fun r => frame I g t F χ r x u) (fun a ha =>
    (frame_chart_smooth P hχ hx hU hs ha).clm_apply contDiffWithinAt_const)
  rw [frame_alongD P hχ hx hU hs hu (hasDerivWithinAt_const s U u),zero_add] at hd
  exact hd

theorem LineAt.components
    (h : LineAt P.metric.toSmoothMetric t (fun r => F (r,x)) Y L A B U s) :
    HasDerivWithinAt (fun r => (Y r,(L r).comp (frame I g t F χ r x)))
      (rhs (fun z => lapse I g t (F (z.1,χ.symm z.2))) (connection I g F J t χ) A B (s,χ x)
        (Y s,(L s).comp (frame I g t F χ s x))) U s := by
  let v := lapse I g t (F (s,x)) • A (L s (normal I g t (F (s,x))))
  have hv : velocity (fun z => lapse I g t (F (z.1,χ.symm z.2))) A (s,χ x)
      (Y s,(L s).comp (frame I g t F χ s x)) = v := by
    simp only [velocity,χ.left_inv hx,ContinuousLinearMap.comp_apply,frame_time,normalVelocity,
      map_smul,inv_smul_smul₀ (lapse_pos (P.timelike _)).ne',v]
  rw [rhs,hv]
  exact h.1.prodMk (LinearAt.components P hχ hx hU hs hu h.2)

end Coordinate

section Uniqueness

variable {T a b : ℝ} (hJ : J.carrier = Icc 0 T) (hT : 0 < T)
    (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B)
    (ha : ∃ C : ℝ, ∀ x, ‖A x‖ ≤ C) (hb : ∃ C : ℝ, ∀ x, ‖B x‖ ≤ C)
    (hU : Icc a b ⊆ J.carrier)

include hJ hT hB hb hU

include hA ha in
theorem line_unique
    (h : ∀ r ∈ Icc a b, LineAt P.metric.toSmoothMetric t (fun u => F (u,x)) Y L A B (Icc a b) r)
    (h' : ∀ r ∈ Icc a b, LineAt P.metric.toSmoothMetric t (fun u => F (u,x)) Y' L' A B (Icc a b) r)
    (hs : s ∈ Icc a b) (hY : Y s = Y' s) (hL : L s = L' s) :
    ∀ r ∈ Icc a b, Y r = Y' r ∧ L r = L' r := by
  intro r hr
  rcases (hs.1.trans hs.2).eq_or_lt with rfl|hab
  · rw [show r = s from (le_antisymm hr.2 hr.1).trans (le_antisymm hs.2 hs.1).symm]
    exact ⟨hY,hL⟩
  let χ := chartAt X x
  have hc := chart_mem_maximalAtlas (I := S) (n := ∞) x
  have hx : x ∈ χ.source := mem_chart_source _ _
  have hu := uniqueDiffOn_Icc hab
  have H := coefficients P hc hJ hT hA hB ha hb
  have hsub : Icc a b ⊆ Icc 0 T := by rwa [← hJ]
  have he := H.unique (χ.map_source hx) ordConnected_Icc hsub
    (fun s hs => LineAt.components P hc hx hU hs (hu _ hs) (h s hs))
    (fun s hs => LineAt.components P hc hx hU hs (hu _ hs) (h' s hs))
    hs (by rw [hY,hL]) hr
  refine ⟨congrArg Prod.fst he,?_⟩
  apply ContinuousLinearMap.ext
  intro v
  obtain ⟨w,rfl⟩ := (frame_invertible P hc (hU hr) hx).surjective v
  exact DFunLike.congr_fun (congrArg Prod.snd he) w

theorem fixed_line_unique {v : ℝ → Target} (hY : ContDiffOn ℝ ∞ Y (Icc a b))
    (hv : ∀ r ∈ Icc a b, HasDerivWithinAt Y (v r) (Icc a b) r)
    (h : ∀ r ∈ Icc a b,
      LinearAt P.metric.toSmoothMetric (fun u => F (u,x)) Y L B (v r) (Icc a b) r)
    (h' : ∀ r ∈ Icc a b,
      LinearAt P.metric.toSmoothMetric (fun u => F (u,x)) Y L' B (v r) (Icc a b) r)
    (hs : s ∈ Icc a b) (hL : L s = L' s) :
    ∀ r ∈ Icc a b, L r = L' r := by
  intro r hr
  rcases (hs.1.trans hs.2).eq_or_lt with rfl|hab
  · rwa [show r = s from (le_antisymm hr.2 hr.1).trans (le_antisymm hs.2 hs.1).symm]
  let χ := chartAt X x
  have hc := chart_mem_maximalAtlas (I := S) (n := ∞) x
  have hx : x ∈ χ.source := mem_chart_source _ _
  have hu := uniqueDiffOn_Icc hab
  have H := coefficients P hc hJ hT (A := fun _ => 0) contDiff_const hB
    ⟨0,fun _ => (norm_zero).le⟩ hb
  have hsub : Icc a b ⊆ Icc 0 T := by rwa [← hJ]
  have he := H.fixed_unique (χ.map_source hx) hsub hY hv
    (fun s hs => LinearAt.components P hc hx hU hs (hu _ hs) (h s hs))
    (fun s hs => LinearAt.components P hc hx hU hs (hu _ hs) (h' s hs))
    hs (by rw [hL]) hr
  apply ContinuousLinearMap.ext
  intro w
  obtain ⟨u,rfl⟩ := (frame_invertible P hc (hU hr) hx).surjective w
  exact DFunLike.congr_fun he u

end Uniqueness

end Curvature.Registration.Scalar
