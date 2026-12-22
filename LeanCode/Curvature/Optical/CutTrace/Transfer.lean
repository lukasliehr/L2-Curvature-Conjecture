import Curvature.Optical.CutTrace.Transfer.Curvature
import Curvature.Optical.CutTrace.Transfer.Fields
import Curvature.Optical.CutTrace.Transfer.Incoming

/-!
# Signed cut rows in the transported positive frame

For `st:a16-null-curvature:trace`, transfer the intrinsic identities
to the given section coordinates. Differentiated traces are metric
contractions of the section covariant derivative. All assertions are
pointwise on the closed slab, so both cap values are the original ones.
-/

open Filter Set Manifold IsManifold Module
open scoped ContDiff Manifold
noncomputable section

namespace Curvature.Optical.CutTrace

open Sharp (X)
open ClosedData
open Tensor (oneFormEquiv)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {s t : ℝ} (H : Hodge.Setting s E M) (ht : t ∈ Icc 0 s)

local notation "S" => 𝓘(ℝ,E)

namespace Transfer

attribute [local instance] charts manifold CutLevel.finite

include ht in
theorem rho_row (x : X) :
    H.ρ (t,x) = -CutTrace.gauss H (t,x) + quadratic H (t,x) := by
  letI := tangent_finite S (point H ht x).val
  have he := ortho H ht x
  have h := ((H.cut ht).identities (point H ht x) he).rho
  simp only [ClosedData.Cut.fields,signed_rho,gauss,
    CutLevel.pairing_eq _ he,second_entry H ht (chi H ht),second_entry H ht (chiBar H ht),
    trace_entry H ht (chi H ht),trace_entry H ht (chiBar H ht)] at h
  rw [h,quadratic]
  ring

theorem sigma_row (x : X) :
    CutTrace.sigma H (t,x) =
      gradOne H H.kappa ht 0 1 x - gradOne H H.kappa ht 1 0 x + mixed H (t,x) := by
  letI := tangent_finite S (point H ht x).val
  have h := ((H.cut ht).identities (point H ht x) (ortho H ht x)).sigma
  have he : (H.d.cutLift ht (point H ht x)).PositiveFrame
      ((H.cut ht).orientation.fibre (t,(point H ht x).val)) (frame H ht x) :=
    positive H ht x
  simp only [ClosedData.Cut.fields,signed_sigma,CutRows.curl_entry he,first_derivative,
    CutRows.area_eq he,second_entry H ht (chi H ht),second_entry H ht (chiBar H ht)] at h
  rw [h,mixed]
  simp only [Fin.sum_univ_two,Bel.Null.J]
  norm_num
  ring

theorem beta_row (x : X) (i : Pair) :
    first H H.β i (t,x) =
      -divergence H H.χ ht i x + dTrace H H.χ ht i x +
        trace H H.χ (t,x) * first H H.kappa i (t,x) - dot H H.χ H.kappa i (t,x) := by
  letI := tangent_finite S (point H ht x).val
  obtain ⟨W,hw,hp,hB⟩ := (regular H ht (point H ht x)).1
  have h := ((H.cut ht).identities (point H ht x) (ortho H ht x)).beta (frame H ht x i)
  simpa only [ClosedData.Cut.fields,signed_beta,
    divergence_entry H ht (chi H ht) x hw hp hB,dTrace_entry H ht (chi H ht) x hw hp hB,
    trace_entry H ht (chi H ht),first_entry,dot_entry H ht (chi H ht)] using h

theorem betaBar_row (x : X) (i : Pair) :
    betaBar H i (t,x) =
      divergence H H.χBar ht i x - dTrace H H.χBar ht i x +
        trace H H.χBar (t,x) * first H H.kappa i (t,x) - dot H H.χBar H.kappa i (t,x) := by
  letI := tangent_finite S (point H ht x).val
  obtain ⟨W,hw,hp,hB⟩ := (regular H ht (point H ht x)).2.1
  have h := ((H.cut ht).identities (point H ht x) (ortho H ht x)).betaBar (frame H ht x i)
  simpa only [ClosedData.Cut.fields,signed_betaBar,
    divergence_entry H ht (chiBar H ht) x hw hp hB,dTrace_entry H ht (chiBar H ht) x hw hp hB,
    trace_entry H ht (chiBar H ht),first_entry,dot_entry H ht (chiBar H ht)] using h

end Transfer

theorem rows : Rows H where
  incoming t ht x i j := H.incoming_form (z := (t,x)) (ClosedData.mem ht) (H.e t x i) (H.e t x j)
  gauss _ ht := Transfer.rho_row H ht
  normal _ ht := Transfer.sigma_row H ht
  beta _ ht := Transfer.beta_row H ht
  betaBar _ ht := Transfer.betaBar_row H ht

end Curvature.Optical.CutTrace
