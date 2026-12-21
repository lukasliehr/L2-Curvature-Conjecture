import Curvature.WaveAtlas.Product.Differential

/-!
# Explicit open-domain diffeomorphisms

The product atlas on the open interval times the label manifold is
compatible with the restriction of the full product atlas. On each
member of the cover, use the actual restricted wave chart, including
its original smooth inverse.
-/

open Filter Set Manifold IsManifold Module TopologicalSpace
open scoped ContDiff Manifold Topology Matrix.Norms.L2Operator Curvature.NormalFoliation
noncomputable section

namespace Curvature.WaveAtlas

open Harmonic (X)
local notation "S" => 𝓘(ℝ,X)
local notation "D₄" => 𝓘(ℝ,Einstein.X)
local notation "A₄" => 𝓘(ℝ,ℝ × X)

def strip (a : ℝ) (Y : Type*) [TopologicalSpace Y] : Opens (ℝ × Y) :=
  ⟨(interval a : Set ℝ) ×ˢ univ,(interval a).isOpen.prod isOpen_univ⟩

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold S ∞ Y] {r R a Λ M T J : ℝ} {N : ℕ} {L : Layout Y r R N}
    {A : Type*} {B : ℕ → ℝ}

open scoped Curvature.WaveAtlas.Local in
def placeDiffeo (a : ℝ) (Y : Type*) [TopologicalSpace Y] [ChartedSpace X Y] :
    OpenSlab a Y ≃ₘ^∞⟮A₄,A₄⟯ strip a Y where
  toFun p := ⟨place p,p.1.property,trivial⟩
  invFun q := (⟨q.val.1,q.property.1⟩,q.val.2)
  left_inv _ := rfl
  right_inv _ := rfl
  contMDiff_toFun := by
    refine (ContMDiff.subtypeVal_comp_iff (strip a Y) _).mp ?_
    exact place_smooth
  contMDiff_invFun := by
    have hc : ContMDiff A₄ A₄ ∞ (Subtype.val : strip a Y → ℝ × Y) := contMDiff_subtype_val
    have ht : ContMDiff A₄ 𝓘(ℝ,ℝ) ∞ (fun q : strip a Y =>
        (⟨q.val.1,q.property.1⟩ : interval a)) := by
      refine (ContMDiff.subtypeVal_comp_iff (interval a) _).mp ?_
      rw [modelWithCornersSelf_prod] at hc ⊢
      exact hc.fst
    have hs : ContMDiff A₄ S ∞ (fun q : strip a Y => q.val.2) := by
      rw [modelWithCornersSelf_prod] at hc ⊢
      exact hc.snd
    rw [modelWithCornersSelf_prod] at ht hs ⊢
    exact ht.prodMk hs

namespace PatchFamily

variable [T2Space Y] [SecondCountableTopology Y] [ConnectedSpace Y]
    [NoncompactSpace Y] {P : Input L A Λ M B} {C : Cutoffs L}
    (Q : PatchFamily P C T J)

def source (ha : 0 < a) (α : A) (i : L.Patches) : Opens (OpenSlab a Y) :=
  ⟨(Q.chart a ha α i).source,(Q.chart a ha α i).open_source⟩

def target (ha : 0 < a) (α : A) (i : L.Patches) : Opens Einstein.X :=
  ⟨(Q.chart a ha α i).target,(Q.chart a ha α i).open_target⟩

def diffeo (ha : 0 < a) (α : A) (i : L.Patches) :
    Q.source ha α i ≃ₘ^∞⟮A₄,D₄⟯ Q.target ha α i where
  toEquiv := (Q.chart a ha α i).toHomeomorphSourceTarget.toEquiv
  contMDiff_toFun := by
    refine (ContMDiff.subtypeVal_comp_iff (Q.target ha α i) _).mp ?_
    exact (Q.chart_smooth ha α i).comp_contMDiff contMDiff_subtype_val (fun x => x.property)
  contMDiff_invFun := by
    refine (ContMDiff.subtypeVal_comp_iff (Q.source ha α i) _).mp ?_
    exact (Q.chart_inverse_smooth ha α i).comp_contMDiff contMDiff_subtype_val (fun x => x.property)

theorem diffeo_apply (ha : 0 < a) (α : A) (i : L.Patches) (p : Q.source ha α i) :
    (Q.diffeo ha α i p).val = (Q.patch α i).Z (p.val.1.val,L.θ i p.val.2) := rfl

end PatchFamily
end Curvature.WaveAtlas
