import Curvature.Registration.BranchLocal.Coordinates

/-!
# Isometry into the original chart

For st:fd034-2:branch-local the registration field stays on the
given side of the reference. The inverse chart germ is composed
with the field on an open physical neighborhood. Thus all tangent
vectors, including directions transverse to the cap, are tested.
-/

open Filter Module Set Metric Manifold IsManifold TopologicalSpace
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Registration
open Harmonic (X)
open Temporal (Leaf inclusion Model)
open Scalar (Target)
open Sobolev (axis)

local notation "S" => 𝓘(ℝ,X)
local notation "D₄" => 𝓘(ℝ,Target)
local notation "A₄" => 𝓘(ℝ,Model)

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

namespace TerminalSetting
attribute [local instance] Change.charts Change.manifold

variable {d} (A : TerminalSetting d)

abbrev comparison := d.reference.y.invFun ∘ A.Y

variable {W : Set M} {x : M}

theorem point_past (h : A.Y x ∈ p.Q₁) :
    A.Y x ∈ A.extension.V ∧ A.Y x 0 ≤ 0 :=
  ⟨A.extension.contains (p.Q₁_subset A.terminal h),h.1.2⟩

theorem point_target (h : A.Y x ∈ p.Q₁) : A.Y x ∈ d.reference.y.target :=
  A.extension.domain (A.point_past h)

theorem comparison_source (h : A.Y x ∈ p.Q₁) :
    A.comparison x ∈ d.reference.y.source := d.reference.y.map_target' (A.point_target h)

theorem comparison_eq (h : A.Y x ∈ p.Q₁) : d.reference.y.toFun (A.comparison x) = A.Y x :=
  d.reference.y.right_inv' (A.point_target h)

theorem comparison_smooth (h : MapsTo A.Y W p.Q₁) :
    ContMDiffOn I I' ∞ A.comparison W :=
  d.reference.inverse_smooth.comp A.registered.solution.smooth.contMDiffOn
    (fun _ hx => A.point_target (h hx))

theorem comparison_deriv (ho : IsOpen W) (h : MapsTo A.Y W p.Q₁) (hx : x ∈ W)
    (v : TangentSpace I x) :
    mvfderiv I' d.reference.y.toFun (A.comparison x) (mfderiv I I' A.comparison x v) =
      mvfderiv I A.Y x v := by
  have he : d.reference.y.toFun ∘ A.comparison =ᶠ[𝓝 x] A.Y :=
    (ho.eventually_mem hx).mono fun _ hz => A.comparison_eq (h hz)
  have he' := he.mfderiv_eq (I := I) (I' := D₄)
  rw [mfderiv_comp _ ((d.reference.smooth.contMDiffAt
    (d.reference.source_open.mem_nhds (A.comparison_source (h hx)))).mdifferentiableAt (by simp))
    (((A.comparison_smooth h).contMDiffAt (ho.mem_nhds hx)).mdifferentiableAt (by simp))] at he'
  exact DFunLike.congr_fun he' v

theorem comparison_germ (ho : IsOpen W) (h : MapsTo A.Y W p.Q₁) (hx : x ∈ W)
    (a : M) (b : M') (ha : x ∈ (extChartAt I a).source)
    (hb : A.comparison x ∈ (extChartAt I' b).source) :
    ∃ f U, ChartRepresentative I I' A.comparison a b x f U := by
  obtain ⟨f,U,R⟩ := A.registered.solution.extensions x a (A.Y x) ha (mem_extChartAt_source _)
  obtain ⟨ψ,V,ho',hm,hψ,hu⟩ := d.reference.inverse _ (A.point_target (h hx)) b hb
  let Z := extChartAt I a
  have hne := (continuousOn_extChartAt_symm a (Z x) (Z.map_source ha)).preimage_mem_nhdsWithin
    (ho.mem_nhds (show Z.symm (Z x) ∈ W by rwa [Z.left_inv ha]))
  obtain ⟨U',hU,hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hne
  obtain ⟨O,hO,ho'',hm'⟩ := _root_.mem_nhds_iff.mp hU
  have hfe {z} (hz : z ∈ Z.source) (hw : Z z ∈ U) : f (Z z) = A.Y z := by
    rw [show f (Z z) = _ from R.agrees _ hz hw,extChartAt_model_space_eq_id]
    rfl
  have hs {z} (hz : z ∈ Z.source) (hw : Z z ∈ (U ∩ f ⁻¹' V) ∩ O) :
      A.comparison z ∈ (extChartAt I' b).source ∧
        ψ (f (Z z)) = extChartAt I' b (A.comparison z) := by
    have H : Z.symm (Z z) ∈ W := hsub ⟨hO hw.2,Z.map_source hz⟩
    rw [Z.left_inv hz] at H
    rw [hfe hz hw.1.1]
    exact hu _ (A.point_target (h H)) (by rw [← hfe hz hw.1.1]; exact hw.1.2)
  exact ⟨ψ ∘ f,(U ∩ f ⁻¹' V) ∩ O,
    (R.smooth.continuousOn.isOpen_inter_preimage R.isOpen ho').inter ho'',
    ⟨⟨R.mem,show f (Z x) ∈ V from (hfe ha R.mem).symm ▸ hm⟩,hm'⟩,
    hψ.comp (R.smooth.mono (fun _ hw => hw.1.1)) (fun _ hw => hw.1.2),
    fun _ hz hw => (hs hz hw).1,fun _ hz hw => (hs hz hw).2⟩

theorem comparison_isometry (ho : IsOpen W) (h : MapsTo A.Y W p.Q₁)
    (hr : ∀ q ∈ W, R1At I g t A.Y A.ref.G A.ref.ν A.setup.U₁ q) :
    IsometryOn I I' g g' W A.comparison := by
  refine ⟨ho,A.comparison_smooth h,fun _ hx => A.comparison_germ ho h hx,?_⟩
  intro q hq u v
  obtain ⟨hv,ht⟩ := A.point_past (h hq)
  have he := A.comparison_eq (h hq)
  have H := d.model_metric A.extension (A.comparison_source (h hq)) (by rwa [he]) (by rwa [he])
    (mfderiv I I' A.comparison q u) (mfderiv I I' A.comparison q v)
  rw [A.comparison_deriv ho h hq,A.comparison_deriv ho h hq,he] at H
  exact ((hr q hq).metric u v).trans H

theorem comparison_future (ho : IsOpen W) (h : MapsTo A.Y W p.Q₁) (hx : x ∈ W)
    (hr : R1At I g t A.Y A.ref.G A.ref.ν A.setup.U₁ x)
    (v : TangentSpace I x) (hf : d.physical.orientation.future x v) :
    d.reference.orientation.future (A.comparison x) (mfderiv I I' A.comparison x v) := by
  obtain ⟨hv,ht⟩ := A.point_past (h hx)
  have he := A.comparison_eq (h hx)
  apply (d.model_future A.extension (A.comparison_source (h hx)) (by rwa [he]) (by rwa [he]) _).mp
  rw [A.comparison_deriv ho h hx,he,A.ref.future_iff (d.model_domain A.extension hv),
    A.ref.isMetricOn.symm _ (d.model_domain A.extension hv) _ (A.ref.ν _)]
  exact hr.future v ((d.physical.future_iff _ _).mp hf)

theorem comparison_boost (ho : IsOpen W) (h : MapsTo A.Y W p.Q₁) (hx : x ∈ W) :
    Boost.value I I' g g' t τ A.comparison x = tilt I g t A.Y A.ref.G A.ref.ν x := by
  obtain ⟨hv,ht⟩ := A.point_past (h hx)
  have he := A.comparison_eq (h hx)
  have hs := A.comparison_source (h hx)
  have hv' := he.symm ▸ hv
  have ht' : d.reference.y.toFun (A.comparison x) 0 ≤ 0 := by rwa [he]
  have H := d.model_metric A.extension hs hv' ht'
    (mfderiv I I' A.comparison x (normal I g t x)) (normal I' g' τ (A.comparison x))
  rw [A.comparison_deriv ho h hx,d.model_normal A.extension hs hv' ht',he] at H
  exact congrArg Neg.neg H.symm

end TerminalSetting
end Curvature.Registration
