import Curvature.Graph.Intrinsic.Embedding.Trace

/-!
# Maximal vacuum data on the embedded graphs

Part (1) of `st:a15-induced:persistence`. At each spatial
label use one of the working charts covering it. The trace
there is the intrinsic trace for the unique clock normal.
-/

open Set Filter IsManifold Manifold TopologicalSpace Module
open scoped ENNReal Manifold ContDiff Topology Curvature.NormalFoliation
noncomputable section

namespace Curvature.Graph.Intrinsic
open Harmonic (X)
open NormalFoliation (Data)
open NormalFoliation.Data (timeField)

local notation "S" => 𝓘(ℝ,X)
local notation "A₄" => 𝓘(ℝ,ℝ × X)
local notation "D₄" => 𝓘(ℝ,Einstein.X)
local notation "b₀" => Initial.basis
local notation "R₁" => 𝓘(ℝ,ℝ)

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold S ∞ Y]
    [T2Space Y] [SecondCountableTopology Y] [ConnectedSpace Y] [NoncompactSpace Y]
    {r R Λ M : ℝ} {n : ℕ} {L : WaveAtlas.Layout Y r R n}
    {A : Type*} {B : ℕ → ℝ} {P : WaveAtlas.Input L A Λ M B}
    {Z : WaveAtlas.Construction.Plan L Λ M}
    (O : WaveAtlas.Construction.Output Z P) (α : A)
    {J : Opens ℝ} {f : J × Y → Z.params.interval} (h : Clock.Ordered X f)
    (hs : Clock.Spacelike (O.collar α).d f) (s : J)

    (ht : ∀ y, (f (s,y)).val ∈ Strip.times Z)
    (hp : ∀ i, ∀ x ∈ Labels.extended Z.selection i,
      ‖fderiv ℝ (Intrinsic.read f s (Labels.label Z.selection i)) x‖ ≤ FirstJets.slope Z.c.C Z.c.a)
    (hz : ∀ i, EqOn (Graph.mean (Strip.metric O α i) (Strip.path O α i)
      (Intrinsic.read f s (Labels.label Z.selection i))) 0 (Labels.working Z.selection i))

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 130000
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000


open Labels (label working extended)
open Strip (metric path)


include ht hp hz in
theorem maximal (y : Y) :
    let H := spacelike h (O.collar α).d hs s
    Initial.trace H.spatial H.k y = 0 := by
  obtain ⟨i,hy,hx⟩ := mem_iUnion.mp ((Labels.cover Z.selection).symm.subset (mem_univ y))
  let c := label Z.selection i
  let r := Intrinsic.read f s c
  have hc := Labels.label_atlas Z.selection i
  have hh := Labels.working_sub Z.selection i hx
  have hb := FirstJets.mem_domain i (ht y) hh
  have hu := trace_in_wave h (O.collar α).d hs s hc hy Z.params.origin (FirstJets.pullback O α i)
    hb (FirstJets.time_negative O α i (ht y) hh)
    (FirstJets.induced_pos O α i (ht y) hh (hp i _ hh))
  have hr : ContDiffOn ℝ 2 r (working Z.selection i) :=
    ((read_smooth h s hc).mono (Labels.working_target Z.selection i)).of_le
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)
  have he (x : X) (hx : x ∈ working Z.selection i) :
      (r x,x) ∈ FirstJets.domain Z i :=
    FirstJets.mem_domain i (ht _) (Labels.working_sub Z.selection i hx)
  have hg := FirstJets.pullback O α i
  exact hu.trans ((mean_eq_jetMean hg.target (working Z.selection i).isOpen hg.source.isOpen
    hg.smooth hg.mapsTo (fun _ hw => Jacobi.time_negative hg (FirstJets.block O α i) hw hw)
    hr he (fun x hx => FirstJets.induced_pos O α i (ht _)
      (Labels.working_sub Z.selection i hx) (hp i x (Labels.working_sub Z.selection i hx))) hx).symm.trans
      (hz i hx))

include hs ht hp hz in
theorem maximal_vacuum :
    DivCurl.MaximalVacuum (E := X) (O.collar α).d.metric (graph f s)
      (N h (O.collar α).d s) (O.collar α).d.orientation :=
  (spacelike h (O.collar α).d hs s).maximal_vacuum (O.collar α).vacuum
    (maximal O α h hs s ht hp hz)

end Curvature.Graph.Intrinsic
