import Curvature.Graph.Heights.Translation.Weak
import Curvature.Graph.Labels.Gradient

/-!
# Extending the translation by the identity on the label manifold

The change is supported in the compact inverse image of the cutoff
support, strictly inside the patch. Both maps of the resulting
diffeomorphism agree locally with the identity past that compact set.
-/

open Filter MeasureTheory Set Metric
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Graph.Heights.Ball
open WaveAtlas (Layout Selection CollarParameters)
open Labels (Index label working)
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    {p : CollarParameters} {E : Layout Y p.r p.R p.N} {S : Selection p E} {i : Index S}
    (P : Ball S i) {h x : X}

open Manifold IsManifold
local notation "I" => 𝓘(ℝ,X)
variable {y : Y} {f g : X → X}

open scoped Classical in
def onLabels (f : X → X) (y : Y) :=
  if y ∈ P.patch then (label S i).symm (f (label S i y)) else y

theorem onLabels_in (f : X → X) (hy : y ∈ P.patch) :
    P.onLabels f y = (label S i).symm (f (label S i y)) := if_pos hy

theorem onLabels_off (f : X → X) (hy : y ∉ P.patch) :
    P.onLabels f y = y := if_neg hy

theorem onLabels_symm (f : X → X) (hx : x ∈ P.O) :
    P.onLabels f ((label S i).symm x) = (label S i).symm (f x) := by
  rw [P.onLabels_in f (P.symm_mem hx),(label S i).right_inv (P.subset_target hx)]

theorem onLabels_outside (hf : ∀ x ∉ tsupport P.η, f x = x)
    (hy : y ∉ (label S i).symm '' tsupport P.η) : P.onLabels f y = y := by
  by_cases hp : y ∈ P.patch
  · have hm : label S i y ∉ tsupport P.η :=
      fun h' => hy ⟨_,h',(label S i).left_inv hp.1⟩
    rw [P.onLabels_in f hp,hf _ hm,(label S i).left_inv hp.1]
  · exact P.onLabels_off f hp

theorem onLabels_inverse (hf : MapsTo f (P.O : Set X) P.O) (hi : Function.LeftInverse g f) :
    Function.LeftInverse (P.onLabels g) (P.onLabels f) := by
  intro y
  by_cases hy : y ∈ P.patch
  · rw [P.onLabels_in f hy,P.onLabels_symm g (hf hy.2),hi _,(label S i).left_inv hy.1]
  · rw [P.onLabels_off f hy,P.onLabels_off g hy]

theorem onLabels_formula (h : X) (u : Y → ℝ) :
    u ∘ P.onLabels (P.move h) = u + P.extend (P.increment h (Labels.read S i u)) := by
  funext y
  rw [Function.comp_apply,Pi.add_apply]
  by_cases hy : y ∈ P.patch
  · rw [P.onLabels_in _ hy,P.extend_on _ hy,increment,Pi.sub_apply,Function.comp_apply,
      Labels.read,Function.comp_apply,Function.comp_apply,(label S i).left_inv hy.1]
    abel
  · rw [P.onLabels_off _ hy,P.extend_off _ hy,add_zero]

variable [IsManifold I ∞ Y] [T2Space Y]

theorem onLabels_smooth (hc : ContDiff ℝ ∞ f) (hm : MapsTo f (P.O : Set X) P.O)
    (hf : ∀ x ∉ tsupport P.η, f x = x) : ContMDiff I I ∞ (P.onLabels f) := by
  intro y
  by_cases hy : y ∈ P.patch
  · have ha := Labels.label_atlas S i
    have hu : ContMDiffOn I I ∞ ((label S i).symm ∘ f ∘ label S i) P.patch :=
      (contMDiffOn_symm_of_mem_maximalAtlas ha).comp
        (hc.contMDiff.comp_contMDiffOn ((contMDiffOn_of_mem_maximalAtlas ha).mono P.patch_source))
        (fun _ hx => P.subset_target (hm hx.2))
    exact (hu.congr (fun _ hx => P.onLabels_in f hx)).contMDiffAt (P.patch_open.mem_nhds hy)
  · have hk := P.compact_η.image_of_continuousOn
      ((label S i).continuousOn_symm.mono (P.support_η.trans P.subset_target))
    have ho : y ∉ (label S i).symm '' tsupport P.η := by
      rintro ⟨x,hx,rfl⟩
      exact hy (P.symm_mem (P.support_η hx))
    exact ((contMDiff_id : ContMDiff I I ∞ (id : Y → Y)) y).congr_of_eventuallyEq
      ((hk.isClosed.isOpen_compl.eventually_mem ho).mono fun _ hz => P.onLabels_outside hf hz)

def labelDiffeo (hh : P.small h) : Y ≃ₘ^∞⟮I,I⟯ Y where
  toFun := P.onLabels (P.move h)
  invFun := P.onLabels (P.undo hh)
  left_inv := P.onLabels_inverse (fun _ => P.mem_move hh) (P.undo_move hh)
  right_inv := P.onLabels_inverse (fun _ => P.mem_undo hh) (P.move_undo hh)
  contMDiff_toFun := P.onLabels_smooth (P.move_smooth h) (fun _ => P.mem_move hh)
    (fun _ => P.move_off h)
  contMDiff_invFun := P.onLabels_smooth (P.smooth_undo hh) (fun _ => P.mem_undo hh)
    (fun _ => P.undo_off hh)

end Curvature.Graph.Heights.Ball
