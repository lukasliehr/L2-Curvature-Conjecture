import Curvature.Geometry.Current.OneForm
import Curvature.Optical.Cylinder.Twisted.Rows
import Curvature.Optical.FixedFace.Plane
import Curvature.Optical.ScreenAlgebra.Fibre

/-!
# The curvature size of a fixed face

Definition `st:fd109-1:energy-fields`, the size `G = |α|+|β|+|ρ|+|σ|+|β̲|` of the curvature on the
face. Two Lorentz frames with the same T and V differ by an isometry of the screen, so each of the
five sizes is a trace over the screen and does not depend on the frame. The frame can therefore be
taken with the orientation of the adapted frame. In vacuum the curvature is an algebraic Weyl
tensor.
-/

open Filter Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Optical.GoodRows

open Bel (IsWeyl firstPair firstPair_apply)
open Bel.Null (Index outgoing incoming axis alpha beta betaBar rho sigma squareSq vectorSq)

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {b c : Basis Slot ℝ V}

/-- A frame can be given either orientation without a change of T and V. -/
theorem exists_oriented {g : LinearMap.BilinForm ℝ V} (hc : Observer.LorentzFrame g c 0)
    (o : Orientation ℝ V Slot) : ∃ b : Basis Slot ℝ V, Observer.LorentzFrame g b 0 ∧
      b 0 = c 0 ∧ b 3 = c 3 ∧ b.orientation = o := by
  rcases c.orientation_eq_or_eq_neg o with h | h
  · exact ⟨c,hc,rfl,rfl,h.symm⟩
  let w : Slot → ℝˣ := Function.update 1 1 (-1)
  have hw (i : Slot) : c.unitsSMul w i = (w i : ℝ) • c i := Basis.unitsSMul_apply i
  have hs (i : Slot) : (w i : ℝ) * w i = 1 := by fin_cases i <;> simp [w]
  refine ⟨c.unitsSMul w,fun i j => ?_,?_,?_,(c.orientation_neg_single 1).trans h.symm⟩
  · rw [hw,hw,map_smul,map_smul,LinearMap.smul_apply,hc i j]
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl,smul_eq_mul,smul_eq_mul,← mul_assoc,hs,one_mul]
    · simp [hij]
  · rw [hw,show w 0 = 1 from rfl,Units.val_one,one_smul]
  · rw [hw,show w 3 = 1 from rfl,Units.val_one,one_smul]

section Trace

variable {g : LinearMap.BilinForm ℝ V} (hb : Observer.LorentzFrame g b 0)
    (hc : Observer.LorentzFrame g c 0) (h₀ : b 0 = c 0) (h₃ : b 3 = c 3)
include hb hc h₀ h₃

/-- The trace over the screen does not depend on the frame with the given T and V. -/
theorem screen_trace (P : LinearMap.BilinForm ℝ V) :
    ∑ i : Index, P (axis b i) (axis b i) = ∑ i : Index, P (axis c i) (axis c i) := by
  have hc' := hc.ortho
  rw [← h₀] at hc'
  have h := Current.sum_diagonal hb.ortho hc' P
  rw [Fin.sum_univ_four,Fin.sum_univ_four,h₀,h₃] at h
  rw [Fin.sum_univ_two,Fin.sum_univ_two]
  change P (b 1) (b 1) + P (b 2) (b 2) = P (c 1) (c 1) + P (c 2) (c 2)
  linarith only [h]

theorem screen_sq (f : V →ₗ[ℝ] ℝ) :
    ∑ i : Index, f (axis b i) ^ 2 = ∑ i : Index, f (axis c i) ^ 2 := by
  have h := screen_trace hb hc h₀ h₃ ((LinearMap.mul ℝ ℝ).compl₁₂ f f)
  simpa only [LinearMap.compl₁₂_apply,LinearMap.mul_apply',← sq] using h

theorem screen_square (P : LinearMap.BilinForm ℝ V) :
    ∑ i : Index, ∑ j : Index, P (axis b i) (axis b j) ^ 2 =
      ∑ i : Index, ∑ j : Index, P (axis c i) (axis c j) ^ 2 := by
  refine (Finset.sum_congr rfl fun i _ => screen_sq hb hc h₀ h₃ (P (axis b i))).trans ?_
  rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl fun j _ => screen_sq hb hc h₀ h₃ (P.flip (axis c j))).trans ?_
  exact Finset.sum_comm

end Trace

variable [FiniteDimensional ℝ V] {F : Tensor V 0 4} {L : V ≃ₗ[ℝ] Dual ℝ V}

/-- The five sizes `|α|,|β|,|ρ|,|σ|,|β̲|` in one frame, with the orientation of the frame. -/
def sizes (b : Basis Slot ℝ V) (L : V ≃ₗ[ℝ] Dual ℝ V) (F : Tensor V 0 4) : Fin 5 → ℝ :=
  ![√(squareSq (alpha b F)),√(vectorSq (beta b F)),|rho b F|,|sigma b F L b.orientation|,
    √(vectorSq (betaBar b F))]

theorem sizes_sum (b : Basis Slot ℝ V) : ∑ i, sizes b L F i = magnitude b L F := by
  rw [Fin.sum_univ_five]
  rfl

theorem sizes_nonneg (b : Basis Slot ℝ V) (i : Fin 5) : 0 ≤ sizes b L F i := by
  fin_cases i
  · exact Real.sqrt_nonneg _
  · exact Real.sqrt_nonneg _
  · exact abs_nonneg _
  · exact abs_nonneg _
  · exact Real.sqrt_nonneg _

/-- The scalar σ is half of the component on the screen pair and the null pair. -/
theorem sigma_screen (h : IsWeyl L F) (hb : Observer.LorentzFrame L.toLinearMap b 0) :
    sigma b F L b.orientation =
      (1/2) * Bel.value F (axis b 0) (axis b 1) (incoming b) (outgoing b) := by
  have hd := (ScreenAlgebra.identities h hb rfl).dual 0 1
  rw [ScreenAlgebra.epsilon_eq hb rfl] at hd
  have hj : Bel.Null.J 0 1 = 1 := rfl
  rw [hd,hj]
  ring

theorem sigma_square (h : IsWeyl L F) (hb : Observer.LorentzFrame L.toLinearMap b 0) :
    |sigma b F L b.orientation| = √((1/8) * ∑ i : Index, ∑ j : Index,
      firstPair F (incoming b) (outgoing b) (axis b i) (axis b j) ^ 2) := by
  have hd := (ScreenAlgebra.identities h hb rfl).dual
  simp only [ScreenAlgebra.epsilon_eq hb rfl] at hd
  simp only [firstPair_apply,hd,Fin.sum_univ_two,show Bel.Null.J 0 0 = 0 from rfl,
    show Bel.Null.J 0 1 = 1 from rfl,show Bel.Null.J 1 0 = -1 from rfl,
    show Bel.Null.J 1 1 = 0 from rfl]
  rw [← Real.sqrt_sq_eq_abs]
  exact congrArg _ (by ring)

/-- The five sizes only depend on T, V and the metric. -/
theorem sizes_congr (h : IsWeyl L F) (hb : Observer.LorentzFrame L.toLinearMap b 0)
    (hc : Observer.LorentzFrame L.toLinearMap c 0) (h₀ : b 0 = c 0) (h₃ : b 3 = c 3) :
    sizes b L F = sizes c L F := by
  have ho : outgoing b = outgoing c := congrArg₂ (· + ·) h₀ h₃
  have hi : incoming b = incoming c := congrArg₂ (· - ·) h₀ h₃
  have hα : squareSq (alpha b F) = squareSq (alpha c F) := by
    have hs (x : V) : ∑ i : Index, Bel.value F (outgoing c) (axis b i) (outgoing c) x ^ 2 =
        ∑ i : Index, Bel.value F (outgoing c) (axis c i) (outgoing c) x ^ 2 :=
      screen_sq hb hc h₀ h₃ (firstPair F (outgoing c) x (outgoing c))
    simp only [squareSq,alpha,Matrix.of_apply,ho]
    rw [Finset.sum_comm]
    refine (Finset.sum_congr rfl fun j _ => hs (axis b j)).trans ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [h.exchange (outgoing c) (axis c i) (outgoing c) _]
    exact hs (axis c i)
  have hβ (f : V →ₗ[ℝ] ℝ) := screen_sq hb hc h₀ h₃ f
  have hβ₁ : vectorSq (beta b F) = vectorSq (beta c F) := by
    have := hβ ((1/2 : ℝ) • (firstPair F (incoming c) (outgoing c)).flip (outgoing c))
    simp only [vectorSq,beta,ho,hi]
    exact this
  have hβ₂ : vectorSq (betaBar b F) = vectorSq (betaBar c F) := by
    have := hβ ((1/2 : ℝ) • (firstPair F (incoming c) (outgoing c)).flip (incoming c))
    simp only [vectorSq,betaBar,ho,hi]
    exact this
  have hσ : |sigma b F L b.orientation| = |sigma c F L c.orientation| := by
    rw [sigma_square h hb,sigma_square h hc,ho,hi,screen_square hb hc h₀ h₃]
  have hρ : rho b F = rho c F := by rw [rho,rho,ho,hi]
  rw [sizes,sizes,hα,hβ₁,hβ₂,hσ,hρ]

end Curvature.Optical.GoodRows

namespace Curvature.Optical.FixedFace

open Bel (ChartPoint ChartSpace)
open Bel.Null (Index outgoing incoming axis)
open Cylinder (Base domain)
open GoodRows (sizes)
open NormalizedPhase.Interval
open Observer (LorentzFrame)

attribute [local instance] Time.Domain.charts Time.Domain.manifold tangent_finite

local notation "A" => NormalizedPhase.Interval.model

variable {S Λ η K : ℝ}

/-- The five sizes in the coordinates of the slab, for a unit vector N and a screen frame f. -/
def slabSizes (B : Lapse.Data S Λ η) (p N : ChartPoint) (f : Index → ChartPoint) : Fin 5 → ℝ :=
  ![√(∑ i, ∑ j, B.four p (B.T p + N) (f i) (B.T p + N) (f j) ^ 2),
    √(∑ i, ((1/2) * B.four p (f i) (B.T p + N) (B.T p - N) (B.T p + N)) ^ 2),
    |(1/4) * B.four p (B.T p - N) (B.T p + N) (B.T p - N) (B.T p + N)|,
    |(1/2) * B.four p (f 0) (f 1) (B.T p - N) (B.T p + N)|,
    √(∑ i, ((1/2) * B.four p (f i) (B.T p - N) (B.T p - N) (B.T p + N)) ^ 2)]

section Continuity

variable {E : Type*} [TopologicalSpace E] {O : Set E} {B : Lapse.Data S Λ η} {p : E → ChartPoint}
    (hp : ContinuousOn p O) (hm : MapsTo p O (Lapse.slab S))
include hp hm

theorem four_continuous {x y u w : E → ChartPoint} (hx : ContinuousOn x O)
    (hy : ContinuousOn y O) (hu : ContinuousOn u O) (hw : ContinuousOn w O) :
    ContinuousOn (fun z => B.four (p z) (x z) (y z) (u z) (w z)) O :=
  ((B.metric_smooth.continuousOn.comp hp hm).clm_apply
    ((((B.curvature_smooth.continuousOn.comp hp hm).clm_apply hx).clm_apply hy).clm_apply
      hw)).clm_apply hu

theorem slabSizes_continuous {N : E → ChartPoint} {f : Index → E → ChartPoint}
    (hN : ContinuousOn N O) (hf : ∀ i, ContinuousOn (f i) O) (i : Fin 5) :
    ContinuousOn (fun z => slabSizes B (p z) (N z) (fun j => f j z) i) O := by
  have hT : ContinuousOn (fun z => B.T (p z)) O :=
    B.T_smooth.continuousOn.comp hp hm
  have h₁ := hT.add hN
  have h₂ := hT.sub hN
  fin_cases i
  · exact (continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
      (four_continuous hp hm h₁ (hf i) h₁ (hf j)).pow 2).sqrt
  · exact (continuousOn_finsetSum _ fun i _ =>
      ((four_continuous hp hm (hf i) h₁ h₂ h₁).const_mul _).pow 2).sqrt
  · exact ((four_continuous hp hm h₂ h₁ h₂ h₁).const_mul _).abs
  · exact ((four_continuous hp hm (hf 0) (hf 1) h₂ h₁).const_mul _).abs
  · exact (continuousOn_finsetSum _ fun i _ =>
      ((four_continuous hp hm (hf i) h₂ h₂ h₁).const_mul _).pow 2).sqrt

end Continuity

namespace Charts

variable {B : Lapse.Data S Λ η} (C : Charts B K) (v : ℝ) {s : ℝ} (hs : s ∈ Ioc 0 S) {z : Base}

local notation "𝓐" => C.cylinder v hs

/-- The curvature `𝓡(X,Y,Z,W) = g(R(X,Y)W,Z)` at a point of the face. -/
def riemann (z : Base) : Tensor (TangentSpace A (C.face v z)) 0 4 := (𝓐).weyl (C.face v z)

theorem riemann_value (hz : z ∈ domain s) (x y u w : TangentSpace A (C.face v z)) :
    Bel.value (C.riemann v hs z) x y u w = B.four (C.faceIn v z) (dι (C.face v z) x)
      (dι (C.face v z) y) (dι (C.face v z) u) (dι (C.face v z) w) := by
  refine ((𝓐).weyl_value (C.face v z) x y u w).trans ((four B (C.face v z) x y u w).trans ?_)
  rw [C.incl_face v (times_mem hs hz)]

/-- In vacuum the curvature has the symmetries, the cyclic identity and the vanishing trace of an
algebraic Weyl tensor. -/
theorem riemann_weyl (hz : z ∈ domain s) :
    Bel.IsWeyl ((𝓐).metric.toSmoothMetric.flat (C.face v z)) (C.riemann v hs z) :=
  (𝓐).weyl_isWeyl ((𝓐).nullBasis_frame hz) (vacuum B _)

/-- The five sizes `|α|,|β|,|ρ|,|σ|,|β̲|` of the curvature on the face with `N = V`. -/
def curvatureSizes (z : Base) : Fin 5 → ℝ := by
  classical
  exact if hz : z ∈ domain s then sizes ((𝓐).nullBasis hz)
    ((𝓐).metric.toSmoothMetric.flat (C.face v z)) (C.riemann v hs z) else 0

/-- The curvature size `G = |α|+|β|+|ρ|+|σ|+|β̲|` on the face. -/
def curvatureSize (z : Base) : ℝ := ∑ i, C.curvatureSizes v hs z i

theorem curvatureSize_goodRows (z : Base) : C.curvatureSize v hs z = (𝓐).goodRows z := by
  classical
  rw [curvatureSize,curvatureSizes]
  by_cases hz : z ∈ domain s
  · rw [dif_pos hz,(𝓐).goodRows_eq hz]
    exact GoodRows.sizes_sum _
  · rw [dif_neg hz,Cylinder.Data.goodRows,dif_neg hz]
    simp

theorem curvatureSizes_nonneg (z : Base) (i : Fin 5) : 0 ≤ C.curvatureSizes v hs z i := by
  classical
  rw [curvatureSizes]
  split_ifs
  · exact GoodRows.sizes_nonneg _ i
  · exact le_rfl

theorem curvatureSize_nonneg (z : Base) : 0 ≤ C.curvatureSize v hs z :=
  Finset.sum_nonneg fun i _ => C.curvatureSizes_nonneg v hs z i

section Frames

variable {b : Basis Slot ℝ (TangentSpace A (C.face v z))}

theorem null_zero (hz : z ∈ domain s) :
    dι (C.face v z) ((𝓐).nullBasis hz 0) = B.T (C.faceIn v z) := by
  rw [(𝓐).nullBasis_apply hz]
  exact (normal_eq B (C.face v z)).trans (by rw [C.incl_face v (times_mem hs hz)])

theorem null_three (hz : z ∈ domain s) :
    dι (C.face v z) ((𝓐).nullBasis hz 3) = (0,V B C.U (C.faceIn v z)) := by
  rw [(𝓐).nullBasis_apply hz]
  exact (congrArg (dι _) ((𝓐).identify_generator z)).trans ((C.N_cylinder _).trans
    (congrArg (fun p => ((0,V B C.U p) : ChartPoint)) (C.incl_face v (times_mem hs hz))))

/-- The sizes are the ones of every orthonormal frame `(T,f₁,f₂,V)`. The orientation of the frame
is used for σ, so a positive frame gives the definition with the orientation of spacetime. -/
theorem curvatureSizes_eq (hz : z ∈ domain s)
    (hb : LorentzFrame (metric B (C.face v z)).toBilinForm b 0)
    (h₀ : dι (C.face v z) (b 0) = B.T (C.faceIn v z))
    (h₃ : dι (C.face v z) (b 3) = (0,V B C.U (C.faceIn v z))) :
    C.curvatureSizes v hs z =
      sizes b ((𝓐).metric.toSmoothMetric.flat (C.face v z)) (C.riemann v hs z) := by
  rw [curvatureSizes,dif_pos hz]
  have hi := (incl_invertible (C.face v z)).injective
  exact GoodRows.sizes_congr (C.riemann_weyl v hs hz) ((𝓐).nullBasis_frame hz) hb
    (hi ((C.null_zero v hs hz).trans h₀.symm)) (hi ((C.null_three v hs hz).trans h₃.symm))

include hs in
/-- There is a frame `(T,f₁,f₂,V)` with the orientation of the adapted frame. -/
theorem exists_frame (hz : z ∈ domain s) : ∃ b : Basis Slot ℝ (TangentSpace A (C.face v z)),
    LorentzFrame (metric B (C.face v z)).toBilinForm b 0 ∧
    dι (C.face v z) (b 0) = B.T (C.faceIn v z) ∧
    dι (C.face v z) (b 3) = (0,V B C.U (C.faceIn v z)) ∧
    b.orientation = (frame B (C.face v z)).orientation := by
  obtain ⟨b,hb,h₀,h₃,ho⟩ := GoodRows.exists_oriented ((𝓐).nullBasis_frame hz)
    (frame B (C.face v z)).orientation
  exact ⟨b,hb,(congrArg (dι (C.face v z)) h₀).trans (C.null_zero v hs hz),
    (congrArg (dι (C.face v z)) h₃).trans (C.null_three v hs hz),ho⟩

/-- The sizes in the coordinates of the slab. -/
theorem curvatureSizes_slab (hz : z ∈ domain s)
    (hb : LorentzFrame (metric B (C.face v z)).toBilinForm b 0)
    (h₀ : dι (C.face v z) (b 0) = B.T (C.faceIn v z))
    (h₃ : dι (C.face v z) (b 3) = (0,V B C.U (C.faceIn v z))) :
    C.curvatureSizes v hs z = slabSizes B (C.faceIn v z) (0,V B C.U (C.faceIn v z))
      fun i => dι (C.face v z) (axis b i) := by
  have ho : dι (C.face v z) (outgoing b) =
      B.T (C.faceIn v z) + (0,V B C.U (C.faceIn v z)) := by rw [outgoing,map_add,h₀,h₃]
  have hi : dι (C.face v z) (incoming b) =
      B.T (C.faceIn v z) - (0,V B C.U (C.faceIn v z)) := by rw [incoming,map_sub,h₀,h₃]
  rw [C.curvatureSizes_eq v hs hz hb h₀ h₃,sizes,
    GoodRows.sigma_screen (C.riemann_weyl v hs hz) hb]
  simp only [Bel.Null.squareSq,Bel.Null.vectorSq,Bel.Null.alpha,Bel.Null.beta,Bel.Null.betaBar,
    Bel.Null.rho,Matrix.of_apply,C.riemann_value v hs hz,ho,hi]
  rfl

end Frames

/-- The sizes are continuous on the closed face, the caps included. -/
theorem curvatureSizes_continuous (i : Fin 5) :
    ContinuousOn (fun z => C.curvatureSizes v hs z i) (domain s) := by
  have hp := (C.faceIn_on v hs).continuousOn
  have hm := C.faceIn_maps v hs
  have hd := (C.faceIn_on v hs).fderivWithin (m := ∞) (domain_unique hs) (by simp)
  have hV : ContinuousOn (fun z => ((0,V B C.U (C.faceIn v z)) : ChartPoint)) (domain s) :=
    continuousOn_const.prodMk (C.V_smooth.smooth.continuousOn.comp hp hm)
  refine (slabSizes_continuous (B := B) hp hm hV
    (f := fun j z => fderivWithin ℝ (C.faceIn v) (domain s) z ((𝓐).frame z j.succ))
    (fun j => (hd.clm_apply ((𝓐).frame_smooth j.succ)).continuousOn) i).congr fun z hz => ?_
  have h := C.curvatureSizes_slab v hs hz ((𝓐).nullBasis_frame hz) (C.null_zero v hs hz)
    (C.null_three v hs hz)
  refine (congrFun h i).trans (congrArg (fun f => slabSizes B _ _ f i) (funext fun j => ?_))
  have hj : axis ((𝓐).nullBasis hz) j = (𝓐).push z ((𝓐).frame z j.succ) := by
    rw [(𝓐).push_frame_succ,axis,(𝓐).nullBasis_apply hz]
    fin_cases j <;> rfl
  exact (congrArg (dι (C.face v z)) hj).trans (C.face_deriv v hs hz _)

theorem curvatureSize_continuous : ContinuousOn (C.curvatureSize v hs) (domain s) :=
  continuousOn_finsetSum _ fun i _ => C.curvatureSizes_continuous v hs i

end Charts
end Curvature.Optical.FixedFace
