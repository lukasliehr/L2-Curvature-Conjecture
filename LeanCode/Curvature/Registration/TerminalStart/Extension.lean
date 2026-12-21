import Curvature.Registration.TerminalStart.Pullback

/-!
# The vacuum side of the terminal extension

For st:fd034-2:terminal-start the negative coordinate region inherits
the vacuum equation by the metric pullback in the original chart.
Only points on the zero face use the supplied smooth metric germs.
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

namespace CapReference
open Chart

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [T2Space M] [SecondCountableTopology M]
    {p : CapParameters} {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    {g : BilinearField I M} {J : Time.Domain} {τ : M → ℝ}
    [∀ s : J, ChartedSpace X (Leaf J τ s)] [∀ s : J, IsManifold S ∞ (Leaf J τ s)]
    (R : CapReference p I g J τ) {q : M} {z : Target}

theorem coordinate_vacuum (hz : z ∈ interior R.y.target) : ricci R.G z = 0 := by
  let q := R.y.invFun z
  have he : R.y.toFun q = z := R.y.right_inv' (interior_subset hz)
  have hq : q ∈ R.y.source := R.y.map_target' (interior_subset hz)
  obtain ⟨_,B⟩ := R.metric.toSmoothMetric.representative_spec q
  obtain ⟨f,D,hm,_,P,H⟩ := R.coord_pullback R.interior_metric (fun _ _ => rfl) hq
    (by rwa [he]) B
  have hf := (H q B.source hm.2).2.1.trans he
  ext u v
  obtain ⟨a,rfl⟩ := (P.invertible hm).surjective u
  obtain ⟨b,rfl⟩ := (P.invertible hm).surjective v
  obtain ⟨v,rfl⟩ := (chartD_invertible I B.source).surjective a
  obtain ⟨w,rfl⟩ := (chartD_invertible I B.source).surjective b
  rw [← hf,← P.ricci_map hm,← R.metric.toSmoothMetric.ricciValue_eq,
    SmoothMetric.ricciValue,R.vacuum]
  rfl

theorem terminal_interior (hs : p.σ = -1) (hz : z ∈ R.y.target) (ht : z 0 < 0) :
    z ∈ interior R.y.target := by
  obtain ⟨U,ho,hU⟩ := R.target_relative
  rw [hU,p.side_terminal hs] at hz ⊢
  let L : Target →L[ℝ] ℝ := EuclideanSpace.proj 0
  exact interior_maximal (show U ∩ L ⁻¹' Iio 0 ⊆ U ∩ {y : Target | y 0 ≤ 0} from
    fun _ hy => ⟨hy.1,(show L _ < 0 from hy.2).le⟩)
    (ho.inter (isOpen_Iio.preimage L.continuous)) ⟨hz.1,ht⟩

theorem terminal_extension (hs : p.σ = -1) :
    Nonempty (ReferenceExtension p.Q R.y.target R.G) := by
  obtain ⟨W,ho,hW⟩ := R.target_relative
  rw [p.side_terminal hs] at hW
  refine reference_extension p.Q_compact R.contains ⟨W,ho,hW⟩ ?_
    (fun z _ => R.G_symm z) (fun _ hz => R.coordinate_frame (R.contains hz))
    (fun _ hz => R.time_negative hz) (fun _ hz _ => R.spatial_positive hz)
    (fun _ hz ht => R.coordinate_vacuum (R.terminal_interior hs hz ht))
  intro z hz
  have ht := R.contains hz
  have hle : z 0 ≤ 0 := ((show z ∈ W ∩ {y : Target | y 0 ≤ 0} from hW ▸ ht)).2
  rcases hle.eq_or_lt with he|hl
  · exact R.germs z ht he
  · exact R.interior_germ (R.terminal_interior hs ht hl)

end CapReference
end Curvature.Registration
