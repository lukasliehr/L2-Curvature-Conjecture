import Curvature.Optical.Negative.ScreenFrame.Normal
import Curvature.Optical.Contraction.Orientation
import Curvature.Optical.Cut.Volume

/-!
# An oriented screen frame normal at the centre

For `st:fd109-2:screen-frame` start with the desired sign at the
chosen point. The normal frame fixes the two prescribed values there.
Continuity keeps the metric volume positive on a smaller open set.
-/

open Filter Module Set IsManifold Bundle TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.Negative

open NormalFoliation

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {I : Opens ℝ} {a : Data (E := E) I M} {O V : Set (I × M)}
    (f : Negative a O) (o : f.Oriented) {p : I × M}

local notation "A" => 𝓘(ℝ,ℝ × E)
local notation "F" => TangentField (ℝ × E) (I × M)

theorem frame_volume_continuous (ho : IsOpen V) (hv : V ⊆ O) {e : Fin 2 → F}
    (he : (f.screen.restrict ho hv).IsFrame e) :
    ContinuousOn (fun q => f.volume o q ![a.T q,f.V q,e 0 q,e 1 q]) V := by
  let X : Slot → F := ![a.T,f.V,e 0,e 1]
  have hs : ∀ i, SmoothOn (X i) V := by
    intro i
    fin_cases i
    · exact a.T_smooth.contMDiffOn
    · exact f.phase.smooth_N.mono hv
    · exact (he.vector 0).1
    exact (he.vector 1).1
  refine (f.volume_smooth o ho hv hs).continuousOn.congr ?_
  intro q _
  exact congrArg (f.volume o q) (by funext i; fin_cases i <;> rfl)

theorem frame_volume_abs (ho : IsOpen V) (hv : V ⊆ O) {e : Fin 2 → F}
    (he : (f.screen.restrict ho hv).IsFrame e) (hp : p ∈ V) :
    |f.volume o p ![a.T p,f.V p,e 0 p,e 1 p]| = 1 := by
  obtain ⟨b,hb,hb'⟩ := he.basis_at hp
  have hh := f.volume_frame o (hv hp) (e := b) hb
  rw [← hb' 0,← hb' 1]
  exact hh

theorem screen_frame (hp : p ∈ O) :
    ∃ (W : Set (I × M)) (ho : IsOpen W) (hw : W ⊆ O) (e : Fin 2 → F),
      p ∈ W ∧ (f.screen.restrict ho hw).IsFrame e ∧
        (∀ q ∈ W, f.volume o q ![a.T q,f.V q,e 0 q,e 1 q] = 1) ∧
        ∀ X i, f.screen.vectorDerivative X (e i) p = 0 := by
  obtain ⟨b,hb,hpos⟩ := f.oriented_basis hp (o.fibre p)
  obtain ⟨V,ho,hv,e,hp',he,he',hD⟩ := f.screen.normal_frame hp b hb
  let r := fun q => f.volume o q ![a.T q,f.V q,e 0 q,e 1 q]
  have hr : r p = 1 := by
    unfold r
    rw [he',he']
    exact hpos
  let W := V ∩ r ⁻¹' Ioi 0
  have hW : IsOpen W :=
    (f.frame_volume_continuous o ho hv he).isOpen_inter_preimage ho isOpen_Ioi
  have hw : W ⊆ V := inter_subset_left
  refine ⟨W,hW,hw.trans hv,e,⟨hp',show 0 < r p from hr.symm ▸ zero_lt_one⟩,
    he.restrict hW hw,?_,hD⟩
  intro q hq
  have hq' : 0 < r q := hq.2
  exact (abs_of_pos hq').symm.trans (f.frame_volume_abs o ho hv he hq.1)

theorem screen_frame_at (hp : p ∈ O) :
    ∃ (W : Set (I × M)) (ho : IsOpen W) (hw : W ⊆ O) (e : Fin 2 → F),
      p ∈ W ∧ (f.screen.restrict ho hw).IsFrame e ∧
        (∀ q ∈ W, f.volume o q ![a.T q,f.V q,e 0 q,e 1 q] = 1) ∧
        ∀ (v : TangentSpace A p) i,
          (f.screen.fibre p).proj (a.smooth.vectorDerivative (e i) p v) = 0 := by
  obtain ⟨W,ho,hw,e,hm,he,hr,hD⟩ := f.screen_frame o hp
  exact ⟨W,ho,hw,e,hm,he,hr,fun v i => hD (fun _ => (v : ℝ × E)) i⟩

end Curvature.Optical.Negative
