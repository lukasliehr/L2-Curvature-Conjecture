import Curvature.Registration.TerminalStart.Connection
import Curvature.Registration.TerminalSetting.Construction
import Curvature.Registration.TerminalSetting.Construction.Shift

/-!
# The two prescribed forms in the translated cap labels

For st:fd034-2:terminal-start the map takes values in the ambient
extension. On the patch it is the given cap map followed by the
original chart. The equalities are for the actual induced tensors.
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

variable (L : d.Extension) {q : d.TopLeaf}

theorem cap_domain {x : Leaf J t d.c} (hx : x ∈ d.U) : d.capCoordinates x ∈ L.V := by
  apply L.contains
  have hm := p.cap_mem le_rfl hx.2.2.le
  rwa [← d.cap_time hx.2.1,Einstein.point_spacePart] at hm

def capLabel (q : d.TopLeaf) : L.V := by
  classical
  exact if h : d.original q ∈ d.U then ⟨d.capCoordinates (d.original q),d.cap_domain L h⟩
    else d.origin L

theorem capLabel_spec (q : d.TopLeaf) (hq : q ∈ d.original ⁻¹' d.U) :
    (d.capLabel L q).val = d.capCoordinates (d.original q) := by
  rw [capLabel,dif_pos (show d.original q ∈ d.U from hq)]

theorem capLabel_deriv (hq : q ∈ d.original ⁻¹' d.U) (v : TangentSpace S q) :
    mfderiv S D₄ ((d.model L).y ∘ d.capLabel L) q v =
      mvfderiv I' d.reference.y.toFun (d.ψ (d.original q)).val
        (mfderiv S I' (inclusion J' τ d.c') (d.ψ (d.original q))
          (mfderiv S S d.ψ (d.original q) (mfderiv S S d.original q v))) := by
  have hx : d.original q ∈ d.U := hq
  have he : (d.model L).y ∘ d.capLabel L =ᶠ[𝓝 q]
      d.reference.y.toFun ∘ inclusion J' τ d.c' ∘ d.ψ ∘ d.original :=
    ((d.U_open.preimage d.original_smooth.continuous).eventually_mem hq).mono
      (fun z hz => d.capLabel_spec L z hz)
  have he' := he.mfderiv_eq (I := S) (I' := D₄)
  have h₀ := d.original_smooth.mdifferentiable (by simp) q
  have h₁ := (d.ψ_smooth.contMDiffAt (d.ψ.open_source.mem_nhds hx.1)).mdifferentiableAt (by simp)
  have h₂ := (d.reference.leaf d.c').mdifferentiable (by simp) (d.ψ (d.original q))
  have h₃ := (d.reference.smooth.contMDiffAt
    (d.reference.source_open.mem_nhds hx.2.1)).mdifferentiableAt (by simp)
  rw [mfderiv_comp (f := inclusion J' τ d.c' ∘ d.ψ ∘ d.original) q h₃
    (h₂.comp (f := d.ψ ∘ d.original) q (h₁.comp q h₀)),
    mfderiv_comp (f := d.ψ ∘ d.original) q h₂ (h₁.comp q h₀),mfderiv_comp q h₁ h₀] at he'
  exact DFunLike.congr_fun he' v

theorem capLabel_first (q : d.TopLeaf) (hq : q ∈ d.original ⁻¹' d.U) :
    inducedField S D₄ (d.capLabel L) (d.model L).g q =
      inducedField S I (inclusion d.physical.forward.toDomain
        (d.physical.shift.clock t) d.forwardCap) g q := by
  have hx : d.original q ∈ d.U := hq
  have hf := ((d.cap_smooth L _ (d.capLabel_spec L)).contMDiffAt
    ((d.U_open.preimage d.original_smooth.continuous).mem_nhds hq)).mdifferentiableAt (by simp)
  have hy := d.cap_image L (d.capLabel L) hq
  have hd := ((d.model L).smooth.contMDiffAt
    ((d.model L).y.open_source.mem_nhds hy)).mdifferentiableAt (by simp)
  have he : (d.model L).y (d.capLabel L q) = d.reference.y.toFun (d.ψ (d.original q)).val :=
    d.capLabel_spec L _ hq
  ext u v
  rw [inducedField_apply,← (d.model L).isometry hy,← mfderiv_comp_apply _ hd hf,
    ← mfderiv_comp_apply _ hd hf,d.capLabel_deriv L hq,d.capLabel_deriv L hq,he,
    d.model_metric L hx.2.1 (d.cap_domain L hx) (d.cap_time hx.2.1).le,
    ← d.translated_first,inducedField_apply,← d.first (d.original q) hx.1]
  rfl

theorem capLabel_second (hs : p.σ = -1) (q : d.TopLeaf) (hq : q ∈ d.original ⁻¹' d.U) :
    inducedField S D₄ (d.capLabel L) (d.model L).k q =
      d.physical.translate.second d.forwardCap q := by
  have hx : d.original q ∈ d.U := hq
  have hf := ((d.cap_smooth L _ (d.capLabel_spec L)).contMDiffAt
    ((d.U_open.preimage d.original_smooth.continuous).mem_nhds hq)).mdifferentiableAt (by simp)
  have hy := d.cap_image L (d.capLabel L) hq
  have he : (d.model L).y (d.capLabel L q) = d.reference.y.toFun (d.ψ (d.original q)).val :=
    d.capLabel_spec L _ hq
  have hl := (d.reference.leaf d.c').mdifferentiable (by simp) (d.ψ (d.original q))
  ext u v
  rw [inducedField_apply,← (d.model L).second_pullback hf hy,(d.model L).second_coords hf hy,
    d.capLabel_deriv L hq,d.capLabel_deriv L hq,he,d.model_second L hs hx.2.1 (d.cap_domain L hx),
    ← d.translated_second,inducedField_apply,← d.second _ hx.1,inducedField_apply,
    CapReference.k]
  exact (d.reference.metric.toSmoothMetric.level_secondForm d.reference.clock
    d.reference.timelike hl _ _).symm

theorem start_setup (hs : p.σ = -1) :
    ∃ Z : d.Setup L, Z.Q₁ = p.Q₁ ∧ Z.base = d.original ⁻¹' d.K p.R₃ ∧
      Z.U = d.original ⁻¹' d.U ∧ ∀ x ∈ Z.U, (Z.ψ x).val = d.capCoordinates (d.original x) :=
  d.setup_exists hs L (d.capLabel L) (d.capLabel_spec L) (d.capLabel_first L)
    (d.capLabel_second L hs)

end MatchedData
end Curvature.Registration
