import Curvature.Registration.TerminalSetting
import Curvature.Registration.BoostImprovement.Cylinder
import Curvature.Registration.BoostImprovement.Physical
import Curvature.Registration.MatchedData.Slice

/-!
# Corestriction to a physical leaf

For Lemma 32.27 (`st:fd034-2:boost-improvement`), at fixed time use
the open inverse image of the graph image on the full physical leaf.
The spatial labels are smooth coordinates. The inverse differential
on a horizontal vector agrees with the full graph differential.
-/

open Filter MeasureTheory Module Set Metric Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Registration
open Harmonic (X volumeMeasure)
open Temporal (Leaf inclusion Model)
open Scalar (Target)
open Sobolev (axis)

local notation "S" => 𝓘(ℝ,X)
local notation "D₄" => 𝓘(ℝ,Target)

variable {E H M N E' H' M' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    [TopologicalSpace H'] [TopologicalSpace M'] [ChartedSpace H' M']
    [TopologicalSpace N] [ChartedSpace X N]
    [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    [T2Space M'] [SecondCountableTopology M'] [MeasurableSpace M'] [BorelSpace M']
    [T2Space N] [SecondCountableTopology N] [ConnectedSpace N] [IsManifold S ∞ N]
    {p : CapParameters} {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    {g : BilinearField I M} {J : Time.Domain} {t : M → ℝ} {F : ℝ × N → M}
    {γ : BilinearField S N} {I' : ModelWithCorners ℝ E' H'} [IsManifold I' ∞ M']
    {g' : BilinearField I' M'} {J' : Time.Domain} {τ : M' → ℝ}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold S ∞ (Leaf J t s)]
    [∀ s : J', ChartedSpace X (Leaf J' τ s)] [∀ s : J', IsManifold S ∞ (Leaf J' τ s)]
    (d : MatchedData p I g J t F γ I' g' J' τ)

namespace TerminalSetting.Branch
attribute [local instance] Change.charts Change.manifold
open BoostImprovement
local notation "D" => 𝓘(ℝ,Model)
variable {d} {A : TerminalSetting d} {a : ℝ} (B : Branch A a)

variable {s : J}

private theorem leaf_nonempty (d : MatchedData p I g J t F γ I' g' J' τ) (s : J) :
    Nonempty (Leaf J t s) := by
  obtain ⟨x,hx⟩ := (show s.val ∈ range t by rw [d.physical.space.onto]; exact s.property)
  exact ⟨⟨x,hx⟩⟩

def cutMap (s : J) (x : X) : Leaf J t s :=
  letI := leaf_nonempty d s
  Function.invFun (inclusion J t s) (B.P (s.val,x))

theorem cut_apply (hs : s.val ∈ Ioc a 0) {x : X} (hx : x ∈ ball (0:X) (p.r s.val)) :
    (B.cutMap s x).val = B.P (s.val,x) := by
  letI := leaf_nonempty d s
  exact Function.invFun_eq (f := inclusion J t s)
    ⟨⟨_,B.time (slice_mem hs hx)⟩,rfl⟩

def cutLabels (A : TerminalSetting d) (s : J) (q : Leaf J t s) := spatial A.Y q.val

theorem label_inverse (q : Leaf J t s) (hq : q.val ∈ B.P '' p.E a) :
    B.P (s.val,cutLabels A s q) = q.val ∧ (s.val,cutLabels A s q) ∈ p.E a := by
  have he : A.Fc q.val = (s.val,cutLabels A s q) := Prod.ext q.property rfl
  rw [← he]
  obtain ⟨z,hz,hq⟩ := hq
  rw [← hq,B.inverse hz]
  exact ⟨rfl,hz⟩

def cutEquiv (s : J) (hs : s.val ∈ Ioc a 0) : PartialEquiv X (Leaf J t s) where
  source := ball 0 (p.r s.val)
  target := (inclusion J t s) ⁻¹' (B.P '' p.E a)
  toFun := B.cutMap s
  invFun := cutLabels A s
  map_source' x hx := ⟨(s.val,x),slice_mem hs hx,(B.cut_apply hs hx).symm⟩
  map_target' q hq := mem_ball_zero_iff.mpr (B.label_inverse q hq).2.2
  left_inv' x hx := by
    rw [cutLabels,B.cut_apply hs hx]
    exact congrArg Prod.snd (B.inverse (slice_mem hs hx))
  right_inv' q hq := by
    apply Subtype.ext
    have hh := B.label_inverse q hq
    exact (B.cut_apply hs (mem_ball_zero_iff.mpr hh.2.2)).trans hh.1

theorem labels_smooth (A : TerminalSetting d) (s : J) :
    ContMDiff S S ∞ (cutLabels A s) :=
  (spatial_smooth A.registered.solution.smooth).comp (d.physical.space.slab.smooth s)

variable (hΩ : IsOpen (B.P '' p.E a)) (hP : ContMDiffOn D I ∞ B.P (p.E a))

include hΩ hP in
theorem label_derivative (q : Leaf J t s) (hq : q.val ∈ B.P '' p.E a) :
    Function.Injective (mfderiv S S (cutLabels A s) q) := by
  let U := (inclusion J t s) ⁻¹' (B.P '' p.E a)
  let i : X → Model := fun x => (s.val,x)
  have ho : IsOpen U := hΩ.preimage (d.physical.space.slab.smooth s).continuous
  have hn : U ∈ 𝓝 q := ho.mem_nhds hq
  have he : B.P ∘ i ∘ cutLabels A s =ᶠ[𝓝 q] inclusion J t s :=
    eventually_of_mem hn fun w hw => (B.label_inverse w hw).1
  have h₁ := (labels_smooth A s).mdifferentiable (by simp) q
  have h₂ : MDifferentiableAt S D i (cutLabels A s q) :=
    (show ContDiff ℝ ∞ i from contDiff_const.prodMk contDiff_id).contMDiff.mdifferentiable (by simp) _
  have hm : MapsTo (i ∘ cutLabels A s) U (p.E a) := fun w hw => (B.label_inverse w hw).2
  have H := mfderivWithin_comp q ((hP _ (hm hq)).mdifferentiableWithinAt (by simp))
    (h₂.comp _ h₁).mdifferentiableWithinAt hm (ho.uniqueMDiffWithinAt hq)
  rw [mfderivWithin_of_mem_nhds hn,he.mfderiv_eq,mfderivWithin_of_mem_nhds hn,
    mfderiv_comp _ h₂ h₁] at H
  intro u v huv
  apply Boost.leaf_injective (d.physical.slice_riemannian s) q
  rw [H]
  exact congrArg (mfderivWithin D I B.P (p.E a) (i (cutLabels A s q)))
    (congrArg (mfderiv S D i (cutLabels A s q)) huv)

def cutChart (s : J) (hs : s.val ∈ Ioc a 0) : MetricCoordinates S (Leaf J t s) := by
  have ho : IsOpen (B.cutEquiv s hs).target := hΩ.preimage (d.physical.space.slab.smooth s).continuous
  have hc : ContMDiffOn S S ∞ (B.cutEquiv s hs).invFun (B.cutEquiv s hs).target :=
    (labels_smooth A s).contMDiffOn
  have hi := Coarea.SpacetimeChart.smooth_inverse (B.cutEquiv s hs) ho hc
    (fun q hq => B.label_derivative hΩ hP q hq)
  refine ⟨B.cutEquiv s hs,?_,isOpen_ball.uniqueDiffOn,ho,hi.of_le (by simp),hc.of_le (by simp)⟩
  letI : MeasurableSpace X := borel X
  letI : BorelSpace X := ⟨rfl⟩
  exact isOpen_ball.measurableSet

theorem cut_form (hs : s.val ∈ Ioc a 0) {x : X} (hx : x ∈ ball (0:X) (p.r s.val)) (v : X) :
    let w := mfderivWithin D I B.P (p.E a) (s.val,x) (0,v)
    (B.cutChart hΩ hP s hs).form (inducedField S I (inclusion J t s) g) x v v =
      g (B.P (s.val,x)) w w := by
  let C := B.cutChart hΩ hP s hs
  let i : X → Model := fun y => (s.val,y)
  have hd : HasFDerivAt i (ContinuousLinearMap.inr ℝ ℝ X) x :=
    (hasFDerivAt_const (𝕜 := ℝ) s.val x).prodMk (hasFDerivAt_id _)
  have hm : MapsTo i C.source (p.E a) := fun _ hy => slice_mem hs hy
  have h₁ := (C.parametrization x hx).mdifferentiableWithinAt one_ne_zero
  have h₂ := (hP _ (hm hx)).mdifferentiableWithinAt (by simp)
  have hu := (C.source_unique x hx).uniqueMDiffWithinAt
  have ha := hd.differentiableAt.mdifferentiableAt.mdifferentiableWithinAt (s := C.source)
  have hc := mfderivWithin_comp x h₂ ha hm hu
  have H := mfderiv_comp_mfderivWithin x
    ((d.physical.space.slab.smooth s).mdifferentiable (by simp) _) h₁ hu
  have hn : C.source ∈ 𝓝 x := isOpen_ball.mem_nhds hx
  have he : inclusion J t s ∘ C.toFun =ᶠ[𝓝 x] B.P ∘ i :=
    eventually_of_mem hn fun _ hy => B.cut_apply hs hy
  rw [mfderivWithin_of_mem_nhds hn,he.mfderiv_eq] at H
  rw [mfderivWithin_of_mem_nhds hn,mfderivWithin_of_mem_nhds hn,
    mfderiv_eq_fderiv,hd.fderiv] at hc
  rw [hc] at H
  rw [MetricCoordinates.form_apply,inducedField_apply]
  change g (inclusion J t s (C.toFun x))
    ((mfderiv S I (inclusion J t s) (C.toFun x)).comp (C.paramD x) v)
    ((mfderiv S I (inclusion J t s) (C.toFun x)).comp (C.paramD x) v) = _
  erw [MetricCoordinates.paramD,← H,show inclusion J t s (C.toFun x) = _ from B.cut_apply hs hx]
  rfl

end TerminalSetting.Branch
end Curvature.Registration
