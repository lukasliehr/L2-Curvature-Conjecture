import Curvature.Registration.Strip.Chart
import Curvature.Registration.Strip.Bounds
import Curvature.Registration.MatchedData.Cap

/-!
# Insertion of the two slabs into the terminal comparison

Lemma 125.11 (`st:fd188-1:strip`). Compare on the full physical
zero fibre of the shifted clock, applying the given matching map
after forgetting cut membership and the affine change of clock.
-/

open Filter MeasureTheory Module Set Metric Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Registration
open Harmonic (X)
open Temporal (Leaf Model)
local notation "A" => 𝓡∂ 4
local notation "S" => 𝓘(ℝ,X)
variable {K v₀ η : ℝ} {W : StripWindow K v₀} {p : FamilyParameters}
    {B : SignedWitness true p.M η} {q : W.Original W.b}
    {ψ : StripCap W B.R}

namespace StripPatch
variable (H : StripPatch W p B.R q ψ)
    (hη : 0 < η) (hW : W.ShiftedBounds η)
    (hc : ∀ x ∈ closedBall (0:X) (p.R₀+p.θ), B.R.ι x ∈ ψ.target)

private theorem pull {M N P : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [TopologicalSpace P] [ChartedSpace X M] [ChartedSpace X N] [ChartedSpace X P]
    (e : M ≃ₘ^∞⟮S,S⟯ N) (f : OpenPartialHomeomorph N P)
    (hf : ContMDiffOn S S ∞ f f.source)
    {g : BilinearField S P} {k : BilinearField S N} {l : BilinearField S M}
    (h : ∀ x ∈ f.source, inducedField S S f g x = k x)
    (he : inducedField S S e k = l) :
    ∀ x ∈ (e.toHomeomorph.transOpenPartialHomeomorph f).source,
      inducedField S S (e.toHomeomorph.transOpenPartialHomeomorph f) g x = l x := by
  intro x hx
  have hd := (hf.contMDiffAt (f.open_source.mem_nhds (show e x ∈ f.source from hx)))
    |>.mdifferentiableAt (by simp)
  have he' : ⇑(e.toHomeomorph.transOpenPartialHomeomorph f) = f ∘ e := rfl
  rw [← he,he']
  ext u v
  rw [inducedField_apply,inducedField_apply,← h (e x) hx,inducedField_apply,
    mfderiv_comp _ hd (e.mdifferentiable (by simp) _)]
  rfl

include H hW hc in
def matched :
    MatchedData (p.terminal W.d_pos hη) A W.metric W.times W.clock
      (W.slab.product W.cap) (W.γ W.cap) A B.R.g B.R.J B.R.τ where
  physical := W.physical p hη
  smooth := (W.physical p hη).smooth_of_clock W.slab.clock
  vacuum := W.slab.vacuum
  maximal := fun a => (W.slab.level a).maximal
  lapse_le := hW.lapse
  physical_bound := W.physical_bound p hη hW
  reference := B.reference W.d_pos hη
  reference_bound := B.reference_bound W.d_pos hη
  c := W.cap
  c' := UnitTime.zero true
  zero := rfl
  zero' := rfl
  ψ := W.upper.toHomeomorph.transOpenPartialHomeomorph ψ
  ψ_smooth := H.smooth.comp W.upper.contMDiff.contMDiffOn (fun _ hx => hx)
  ψ_inverse := W.upper.symm.contMDiff.comp_contMDiffOn H.inverse
  first := pull W.upper ψ H.smooth H.first W.terminal_forms.1
  second := pull W.upper ψ H.smooth H.second W.terminal_forms.2
  covers := fun x hx => ⟨B.R.ι x,hc x hx,((B.R.coordinate_inverse 0 x).trans (B.R.Y_zero x)).symm⟩

theorem upper_inverse {x : X} (hx : ‖x‖ ≤ p.R₀+p.θ) :
    W.upper ((H.matched hη hW hc).capInverse x) = ψ.symm (B.R.ι x) := by
  let d := H.matched hη hW hc
  have he : d.reference.atTime d.c' x = B.R.ι x :=
    Subtype.ext ((d.atTime_cap hx).trans ((B.R.coordinate_inverse 0 x).trans (B.R.Y_zero x)))
  change W.upper (W.upper.symm (ψ.symm (d.reference.atTime d.c' x))) = _
  rw [he,W.upper.apply_symm_apply]

end StripPatch
end Curvature.Registration
