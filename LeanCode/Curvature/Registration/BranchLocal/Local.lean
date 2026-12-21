import Curvature.Registration.BranchLocal.Inverse
import Curvature.Registration.BranchLocal.Immersion

/-!
# Local smoothness and comparison on a relative graph

The inverse and immersion conclusions of st:fd034-2:branch-local
also hold with an included lower face when the graph covers it.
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

structure LocalGraph (A : TerminalSetting d) (P : Model → M) (η : Model → ℝ)
    (D : Set Model) : Prop where
  sectionOn : SectionOn t A.Y P η D
  right : ∀ q ∈ P '' D, P (A.Fc q) = q ∧ A.Fc q ∈ D
  uniqueDiff : UniqueDiffOn ℝ D
  inverse : ∀ z ∈ D, ∃ c : Temporal.ClockChart I J t (P z), ⇑c.e = A.Fc ∧
    P =ᶠ[𝓝[D] z] c.e.symm
  smooth : ContMDiffOn A₄ I ∞ P D
  height_smooth : ContDiffOn ℝ ∞ η D
  Y_germ : ∀ z ∈ D, Coarea.ExtendsAt ∞ D z (A.Y ∘ P)
  height_germ : ∀ z ∈ D, Coarea.ExtendsAt ∞ D z η
  open_image : IsOpen (P '' D)
  in_box : MapsTo (A.Y ∘ P) D p.Q₁
  isometry : IsometryOn I I' g g' (P '' D) A.comparison
  image : MapsTo A.comparison (P '' D) d.reference.y.source
  future : ∀ q ∈ P '' D, ∀ v, d.physical.orientation.future q v →
    d.reference.orientation.future (A.comparison q) (mfderiv I I' A.comparison q v)
  boost_eq : ∀ q ∈ P '' D,
    Boost.value I I' g g' t τ A.comparison q = tilt I g t A.Y A.ref.G A.ref.ν q

variable {D : Set Model} {P : Model → M} {η : Model → ℝ} {z : Model}

theorem local_graph (hsec : SectionOn t A.Y P η D)
    (hD : ∀ z ∈ D, D ∈ 𝓝[J.carrier ×ˢ (univ : Set X)] z)
    (hr : ∀ z ∈ D, R1At I g t A.Y A.ref.G A.ref.ν A.setup.U₁ (P z))
    (hin : MapsTo (A.Y ∘ P) D p.Q₁) : A.LocalGraph P η D := by
  have ho := A.section_open hsec hD hr
  have hbox : MapsTo A.Y (P '' D) p.Q₁ := by
    rintro _ ⟨w,hw,rfl⟩
    exact hin hw
  have hreg : ∀ q ∈ P '' D, R1At I g t A.Y A.ref.G A.ref.ν A.setup.U₁ q := by
    rintro _ ⟨w,hw,rfl⟩
    exact hr w hw
  have hh : ∀ w ∈ D, Coarea.ExtendsAt ∞ D w η :=
    fun w hw => A.section_height_germ hsec hw (hr w hw)
  refine ⟨hsec,?_,A.unique_parameters hsec hD,
    fun w hw => A.inverse_of_section hsec hw (hr w hw),
    fun w hw => A.section_smooth hsec hw (hr w hw),Scalar.smooth_of_germs hh,
    fun w hw => A.section_Y_germ hsec hw (hr w hw),hh,ho,hin,
    A.comparison_isometry ho hbox hreg,fun _ hq => A.comparison_source (hbox hq),
    fun q hq => A.comparison_future ho hbox hq (hreg q hq),
    fun _ hq => A.comparison_boost ho hbox hq⟩
  rintro _ ⟨w,hw,rfl⟩
  rw [show A.Fc (P w) = w from hsec.left w hw]
  exact ⟨rfl,hw⟩

namespace LocalGraph
variable {A} (H₀ : A.LocalGraph P η D)

include H₀ in
theorem injective {q : M} (hq : q ∈ P '' D) :
    Function.Injective (mfderiv I I' A.comparison q) := by
  intro v w he
  apply d.physical.space.slab.metric.nondegenerate q
  apply ContinuousLinearMap.ext
  intro u
  rw [H₀.isometry.metric _ hq,H₀.isometry.metric _ hq,he]

include H₀ in
theorem geometry (hz : z ∈ D) (hν : tilt I g t A.Y A.ref.G A.ref.ν (P z) ≤ 5/4) :
    GraphMetric.Estimates d P η A.comparison D z := by
  have hm := mem_image_of_mem P hz
  have he : EqOn (d.reference.y.toFun ∘ A.comparison ∘ P)
      (fun w => Einstein.point (η w) w.2) D :=
    fun w hw => (A.comparison_eq (H₀.in_box hw)).trans (H₀.sectionOn.value w hw)
  refine d.graph_metric hz (H₀.uniqueDiff _ hz)
    ((H₀.smooth _ hz).mdifferentiableWithinAt (by simp))
    ((H₀.height_smooth _ hz).differentiableWithinAt (by simp)) (fun w => H₀.sectionOn.time w)
    he H₀.isometry hm (H₀.image hm) ?_ (H₀.future _ hm) ?_
  · rw [← H₀.sectionOn.value z hz]
    exact p.Q₁_subset A.terminal (H₀.in_box hz)
  · rwa [H₀.boost_eq _ hm]

end LocalGraph
end TerminalSetting
end Curvature.Registration
