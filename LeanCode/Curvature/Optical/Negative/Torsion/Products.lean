import Curvature.Optical.Negative.Torsion.Bracket

/-!
# Projected products on the screen

For `st:fd109-2:incoming-full`, keep both slot corrections with the
same screen projector. Smooth local screen tests on smaller open
sets suffice to compute the ambient projected tensor.
-/

open Filter Module Set IsManifold Bundle TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.ScreenField
open Tensor (oneFormEquiv)

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [Fintype ι] [DecidableEq ι] {b : Basis ι ℝ E} {U W : Set M}
    {g : BilinearField 𝓘(ℝ,E) M} {hg : SmoothMetric 𝓘(ℝ,E) g} (s : ScreenField hg U)
    {p : M} {ho : IsOpen W} {hw : W ⊆ U} {X Y : TangentField E M}

local notation "I" => 𝓘(ℝ,E)

theorem two_project {F : Tensor.Field E M 0 2} (hF : s.IsForm b F) (hp : p ∈ U)
    (x y : TangentSpace I p) :
    letI := tangent_finite I p
    bilinear (F p) ((s.fibre p).proj x) ((s.fibre p).proj y) = bilinear (F p) x y := by
  letI := tangent_finite I p
  have he := s.projectForm_value F p ![x,y]
  rw [hF.2 p hp, value_two, value_two] at he
  exact he.symm

theorem derivative_two {F : Tensor.Field E M 0 2} (hp : p ∈ W) (hF : s.IsForm b F)
    (hX : (s.restrict ho hw).IsVector X) (hY : (s.restrict ho hw).IsVector Y)
    (Z : TangentField E M) :
    letI := tangent_finite I p
    bilinear (s.derivative b Z F p) (X p) (Y p) =
      act Z (fun q => value (F q) ![X q,Y q]) p -
        (bilinear (F p) (s.vectorDerivative Z X p) (Y p) +
          bilinear (F p) (X p) (s.vectorDerivative Z Y p)) := by
  letI := tangent_finite I p
  let t := s.restrict ho hw
  let V : Fin 2 → TangentField E M := ![X,Y]
  have hV (i) : t.IsVector (V i) := by
    fin_cases i
    · exact hX
    · exact hY
  have hr : t.IsForm b F := ⟨regular_mono hF.1 hw,fun q hq => hF.2 q (hw hq)⟩
  have h := t.derivative_value hp hr Z hV
  have he : (fun q => value (F q) (fun i => V i q)) = fun q => value (F q) ![X q,Y q] := by
    funext q
    exact congrArg (value (F q)) (by funext i; fin_cases i <;> rfl)
  rw [he, Fin.sum_univ_two] at h
  simp only [value_two, Function.update_self, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1),
    Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0), V, Matrix.cons_val_zero,
    Matrix.cons_val_one] at h
  exact h

theorem local_pair (hp : p ∈ U) (x y : (s.fibre p).plane) :
    ∃ (W : Set M) (ho : IsOpen W) (hw : W ⊆ U) (X Y : TangentField E M),
      p ∈ W ∧ (s.restrict ho hw).IsVector X ∧ (s.restrict ho hw).IsVector Y ∧
        X p = x.val ∧ Y p = y.val := by
  obtain ⟨D,hd,hdU,X,hpd,hX,hx⟩ := s.local_extension hp x
  obtain ⟨B,hb,_,Y,hpb,hY,hy⟩ := s.local_extension hp y
  exact ⟨D ∩ B, hd.inter hb, inter_subset_left.trans hdU, X, Y, ⟨hpd,hpb⟩,
    ⟨hX.1.mono inter_subset_left,fun q hq => hX.2 q hq.1⟩,
    ⟨hY.1.mono inter_subset_right,fun q hq => hY.2 q hq.2⟩, hx, hy⟩

end Curvature.Optical.ScreenField
