import Curvature.Regional.Contraction.Fields

/-!
# Testing one curl component on the cut faces

Lemma `st:scalar-region:contraction`. At an interior point the
spatial entries of the null covector are the three components of
the unit normal to the section. The time column is zero. The excluded
endpoint set is null for each individual face measure.
-/

open Filter MeasureTheory Set Module IsManifold
open scoped ENNReal Manifold ContDiff Topology Real
noncomputable section

namespace Curvature.Regional.Contraction
open Cartan (ReferenceSlab PhaseFamily Coefficients Potential)
open ScalarRegion (cutDerivative projection SmoothNear normalEntry)
open WeylArray (epsilon)
open Angular (Sphere σ)
open Harmonic (X)
open Temporal (Leaf)
open Connection (Setting)

local notation "S" => 𝓘(ℝ,X)

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M}
    {t : M → ℝ} {C : Setting I g t} {K : Type*} {z : K → M → ℝ} {D : Set M}
variable {J : Time.Domain} {a : J} {b : ℝ}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold S ∞ (Leaf J t s)]
    {Φ : ℝ × Leaf J t a → M} [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    {h : ReferenceSlab C J a b Φ}
    {Γ : Type*} [MeasurableSpace Γ] {C₀ : ℝ} {ν : Measure Γ} {P : PhaseFamily h C₀ ν}

variable [Fintype K]

omit [BorelSpace M] [SecondCountableTopology M] in
theorem face_pointwise (P : PhaseFamily h C₀ ν) (z : K → M → ℝ) (k : Spatial)
    (γ : Γ) (w : Sphere) (p : M) (hp : t p ∈ interior (P.cut γ)) :
    ‖∑ i, g p (P.L γ w p) (C.e i p) • weights k (gradient C z p) i‖ ≤
      projected P z γ w p := by
  let L := P.L γ w p
  have he : (fun i : Spatial => g p L (C.e i.succ p)) = normalEntry C p L := by
    funext i
    have hh : g p (normal I g t p) (C.e i.succ p) = 0 := by
      rw [← C.e_zero,C.gram,if_neg (Ne.symm (Fin.succ_ne_zero i))]
    rw [normalEntry,map_sub,sub_apply,hh,sub_zero]
  have hn := ScalarRegion.normalEntry_unit C p L (P.null _ _ _ hp) (P.normalized _ _ _ hp)
  rw [combine k _ (fun i => g p L (C.e i p)),he,projected]
  simp_rw [(ScalarRegion.cutDerivative_interior P z γ w p hp).1]
  exact project_bound k _ _ hn

def term (C : Setting I g t) (z : K → M → ℝ) (k : Spatial) (φ : M → ℝ) (p : M) :=
  ∑ i, Connection.D I (C.e i) φ p • weights k (gradient C z p) i

variable [MeasurableSpace E] [BorelSpace E] [T2Space M]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (e : OrthonormalBasis ι ℝ E)

theorem term_bound {φ : M → ℝ} {c : Coefficients ν}
    (hr : P.Represents e c J.carrier φ) (hD : IsCompact D) (hz : SmoothNear I D z)
    (k : Spatial) {F : ℝ≥0∞} (hF : projectedFlux P D z ≤ F) :
    eLpNorm (term C z k φ) 2 ((h.spacetime e).restrict D) ≤
      ENNReal.ofReal (2*√2*π) * ENNReal.ofReal (√C₀) * c.budget * F := by
  refine atoms_continuous e hr hD (fun i p => weights k (gradient C z p) i)
    (weights_continuous C hz k) ?_
  intro γ w v
  refine le_trans ?_ ((le_iSup_of_le γ (le_iSup_of_le w (le_iSup_of_le v le_rfl))).trans hF)
  have he : ∀ᵐ q ∂P.faceMeasure γ w v, t q.val ∈ interior (P.cut γ) :=
    ae_iff.mpr (P.face_ends γ w v)
  apply eLpNorm_mono_ae
  filter_upwards [ae_restrict_of_ae he] with p hp
  exact (face_pointwise P z k γ w p.val hp).trans (Real.le_norm_self _)

end Curvature.Regional.Contraction
