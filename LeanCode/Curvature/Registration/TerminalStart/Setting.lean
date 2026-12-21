import Curvature.Registration.TerminalStart.Registration

/-!
# The working setting and the field identity

For st:fd034-2:terminal-start the identification theorem is applied
on the intersection of two open cap patches. The resulting open set
contains K_R and carries the original comparison, preserving the cap
map and the physical future normal wherever it meets the zero level.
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

namespace MatchedData
attribute [local instance] Change.charts Change.manifold

namespace InitialMatch
variable {d} (m : d.InitialMatch)

theorem identify (hs : p.σ = -1) (L : d.Extension)
    (Z : d.Setup L) (hbox : Z.Q₁ = p.Q₁) (hb : Z.base = d.original ⁻¹' d.K p.R₃)
    (hc : ∀ x ∈ Z.U, (Z.ψ x).val = d.capCoordinates (d.original x)) (f : d.Field Z) :
    ∃ O : Set M, O ⊆ m.region Z ∧ (∀ q ∈ d.K p.R, q.val ∈ O) ∧
      R1 I g (d.physical.shift.clock t) f.Y (d.model L).G (d.model L).ν Z.U₁ O ∧
      EqOn f.Y m.Y O := by
  let V := interior Z.base ∩ (Subtype.val ⁻¹' m.region Z)
  have ho : IsOpen V := isOpen_interior.inter ((m.region_open Z).preimage continuous_subtype_val)
  have he (q : d.TopLeaf) (hq : q ∈ V) :
      m.Y q.val = Z.Y₀ q ∧ pushedNormal I g (d.physical.shift.clock t) m.Y q.val = Z.Y₁ q ∧
        Z.Y₁ q = (d.model L).ν (m.Y q.val) := by
    have hu := interior_subset hq.1
    have hw : q.val ∈ m.region Z := hq.2
    have hh : m.Φ q.val = (d.ψ (d.original q)).val := (m.cap (d.original q) hw.1).2.1
    have hy : m.Y q.val = Z.target q := by
      rw [Y,Function.comp_apply,hh]
      exact (hc q (Z.subset hu)).symm
    rw [(Z.traces hu).1,(Z.traces hu).2,m.cap_normal Z hs q hw,hy]
    exact ⟨rfl,rfl,rfl⟩
  obtain ⟨O,hO,hn,hr,hy,_⟩ := d.physical.translate.cap_start Z.smooth Z.top ho
    (fun _ hx => hx.2) (d.model L).isMetricOn Z.subV Z.B_eq f.choice.A_smooth Z.B_smooth
    f.choice.A_bound Z.B_bound (Z.fix f.choice) ((d.model L).ν_smooth.continuousOn.mono Z.subV)
    f.line f.solution.smooth f.trace (fun _ hp => m.smoothAt hp.1) (m.registration Z hs) he
  refine ⟨O,hO,?_,hr,hy⟩
  intro q hq
  apply hn (d.translated q)
  refine ⟨?_,m.cap_mem Z hbox _ (d.K_mono p.R_lt.le hq)⟩
  rw [hb]
  exact interior_maximal (preimage_mono interior_subset)
    (isOpen_interior.preimage d.original_smooth.continuous)
    (d.K_interior (p.R_lt.trans p.R₂_lt) p.R₃_lt hq)

include m in
theorem setting (hs : p.σ = -1) :
    ∃ A : TerminalSetting d, R1 I g (d.physical.shift.clock t) A.Y A.ref.G A.ref.ν A.setup.U₁ A.W := by
  obtain ⟨L⟩ := d.reference.terminal_extension hs
  obtain ⟨Z,hbox,hb,hu,hc⟩ := d.start_setup L hs
  obtain ⟨f⟩ := Z.register
  obtain ⟨O,hO,hn,hr,hy⟩ := m.identify hs L Z hbox hb hc f
  have hw : O ⊆ m.W := hO.trans inter_subset_left
  exact ⟨⟨hs,L,Z,hbox,hb,hu,hc,f,O,m.Φ,m.isometry.restrict hr.openSet hw,hn,
    fun _ hx => m.image (hw hx),fun x hx => m.future x (hw hx),fun _ hx => hy hx,
    fun q hq => m.cap q (hw hq)⟩,hr⟩

end InitialMatch
end MatchedData
end Curvature.Registration
