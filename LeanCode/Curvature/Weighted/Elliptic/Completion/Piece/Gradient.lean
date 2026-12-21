import Curvature.Weighted.Elliptic.Completion.Piece.Cutoff
import Curvature.Measure.Mollifier.Product
import Curvature.Weighted.Locality.Tests

/-!
# The global weak gradient of each zero-extended piece

For `st:weighted-elliptic-a:AE-complete` use the weak product rule
on the chart and the zero equation on the complement of the closed
support image. These two open sets cover the entire coordinate space.
-/

open Filter MeasureTheory Metric Set IsManifold Manifold TopologicalSpace
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.Weighted.Elliptic

open Sobolev (classicalGradient HasWeakDeriv HasWeakGradient axis)
open Green (Covector entries)

local notation "I" => 𝓘(ℝ, X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [ConnectedSpace M] [T2Space M] [SecondCountableTopology M]


namespace CoreAtlas

variable (A : CoreAtlas M) (u : M → ℝ) (q : Covector M)

def pieceGradient (i : A.Index) : X → X :=
  A.energyCutoff i • ((A.chart i).target.indicator (entries (A.chart i) q)) +
    ((A.chart i).target.indicator (u ∘ (A.chart i).symm)) • classicalGradient (A.energyCutoff i)

theorem scalarPiece_eq (i : A.Index) :
    A.scalarPiece u i = A.energyCutoff i •
      ((A.chart i).target.indicator (u ∘ (A.chart i).symm)) := by
  funext x
  by_cases hx : x ∈ (A.chart i).target
  · rw [Pi.smul_apply',indicator_of_mem hx,A.scalarPiece_on i u hx,A.energyCutoff_on i hx]
    rfl
  · rw [Pi.smul_apply',indicator_of_notMem hx,smul_zero]
    exact A.piece_off i _ (fun h => hx (A.image_target i h))

theorem piece_off_both (i : A.Index) :
    ∀ x ∉ A.chart i '' tsupport (A.ζ i), A.scalarPiece u i x = 0 ∧ A.pieceGradient u q i x = 0 := by
  intro x hx
  have he := A.energyCutoff_off i hx
  refine ⟨A.piece_off i _ hx,?_⟩
  rw [pieceGradient,Pi.add_apply,Pi.smul_apply',Pi.smul_apply',he.eq_of_nhds,Pi.zero_apply,
    gradient_zero_of_constant (a := 0) he,zero_smul,smul_zero,add_zero]

theorem pieceGradient_on (i : A.Index) {x : X} (hx : x ∈ (A.chart i).target) :
    A.pieceGradient u q i x =
      A.ζ i ((A.chart i).symm x) • entries (A.chart i) q x +
      u ((A.chart i).symm x) • classicalGradient (A.ζ i ∘ (A.chart i).symm) x := by
  have he : A.energyCutoff i =ᶠ[𝓝 x] A.ζ i ∘ (A.chart i).symm :=
    ((A.chart i).open_target.eventually_mem hx).mono fun _ hy => A.energyCutoff_on i hy
  rw [pieceGradient,Pi.add_apply,Pi.smul_apply',Pi.smul_apply',indicator_of_mem hx,
    indicator_of_mem hx,A.energyCutoff_on i hx,classicalGradient,classicalGradient,he.fderiv_eq]
  rfl

variable [MeasurableSpace M] [BorelSpace M] {g : BilinearField I M} {hg : IsRiemannian I g}
    {u q}

theorem piece_weak (h : Green.WeakDifferential hg univ u q) (i : A.Index) :
    HasWeakGradient ⊤ (A.scalarPiece u i) (A.pieceGradient u q i) := by
  let c := A.chart i
  let F := c '' tsupport (A.ζ i)
  let V : Bool → Region := fun b => if b then target c else ⟨Fᶜ,(A.closed_image i).isOpen_compl⟩
  have hc : ((⊤ : Region) : Set X) ⊆ ⋃ b, (V b : Set X) := by
    intro x _
    by_cases hx : x ∈ c.target
    · exact mem_iUnion.mpr ⟨true,hx⟩
    exact mem_iUnion.mpr ⟨false,fun h => hx (A.image_target i h)⟩
  have hw (j : Fin 3) : HasWeakDeriv volume ⊤ [axis j] (A.scalarPiece u i)
      (fun x => A.pieceGradient u q i x j) := by
    apply Locality.weak V hc
    intro b
    cases b with
    | true =>
      have hh := (h.chart c (A.atlas i) (subset_univ _) j).mul_cutoff (A.cutoff_smooth i)
      refine hh.congr ?_ ?_
      · filter_upwards [ae_restrict_mem c.open_target.measurableSet] with x hx
        exact (A.scalarPiece_on i u hx).symm
      · filter_upwards [ae_restrict_mem c.open_target.measurableSet] with x hx
        rw [A.pieceGradient_on u q i hx]
        change _ + fderiv ℝ _ x (axis j) * _ = _ + u (c.symm x) * fderiv ℝ _ x (axis j)
        rw [mul_comm (u (c.symm x))]
        rfl
    | false =>
      have hz : HasWeakDeriv volume (V false) [axis j] (0 : X → ℝ) 0 :=
        ⟨locallyIntegrableOn_zero,locallyIntegrableOn_zero,fun _ => by simp⟩
      refine hz.congr ?_ ?_
      · exact (ae_restrict_mem (V false).isOpen.measurableSet).mono fun x hx =>
          (A.piece_off_both u q i x hx).1.symm
      · filter_upwards [ae_restrict_mem (V false).isOpen.measurableSet] with x hx
        rw [(A.piece_off_both u q i x hx).2]
        rfl
  exact ⟨(hw 0).source,hw⟩

end CoreAtlas
end Curvature.Weighted.Elliptic
