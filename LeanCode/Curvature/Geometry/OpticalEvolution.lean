import Curvature.Geometry.OpticalEvolution.Curvature

/-!
# Evolution of the null second form

Lemma `st:fd010-2:screen-evolution`. The two fields testing the
projected derivative are local. Only the first slot of the connection
contains the generator. The final equality is between the canonical
projected spacetime tensors.
-/

open Filter Module Set IsManifold Bundle TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.Phase
open NormalFoliation

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {I : Opens ℝ} {a : Data (E := E) I M} {U : Set (I × M)}
    (f : Phase a U) {p : I × M}

local notation "A" => 𝓘(ℝ,ℝ × E)
local notation "S" => 𝓘(ℝ,E)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
set_option maxRecDepth 3000

variable {W : Set (I × M)} {X Y : TangentField (ℝ × E) (I × M)}

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℝ (ℝ × E))

theorem evolution_test (ho : IsOpen W) (hw : W ⊆ U) (hp : p ∈ W)
    (hX : (f.screen.restrict ho hw).IsVector X)
    (hY : (f.screen.restrict ho hw).IsVector Y) :
    letI := tangent_finite A p
    bilinear (f.screen.derivative b f.L f.chi p) (X p) (Y p) =
      -bilinear (f.chiSquare p) (X p) (Y p) - f.d p * bilinear (f.chi p) (X p) (Y p) -
        bilinear (f.alpha p) (X p) (Y p) := by
  letI := tangent_finite A p
  let r := f.screen.restrict ho hw
  let V : Fin 2 → TangentField (ℝ × E) (I × M) := ![X,Y]
  have hV (i) : r.IsVector (V i) := by
    fin_cases i
    · exact hX
    · exact hY
  have he : (fun q => value (f.chi q) (fun i => V i q)) =ᶠ[𝓝 p]
      (fun q => a.metric q (a.smooth.cov X f.L q) (Y q)) := by
    filter_upwards [ho.eventually_mem hp] with q hq
    letI := tangent_finite A q
    rw [value_two]
    exact f.chi_pair q X (hX.2 q hq) (hY.2 q hq)
  have hc : act f.L (fun q => value (f.chi q) (fun i => V i q)) p =
      act f.L (fun q => a.metric q (a.smooth.cov X f.L q) (Y q)) p :=
    DFunLike.congr_fun (he.mfderiv_eq (I := A) (I' := 𝓘(ℝ,ℝ))) (f.L p)
  have hF : r.IsForm b f.chi :=
    ⟨regular_mono (f.isForm_chi b).1 hw,fun q hq => (f.isForm_chi b).2 q (hw hq)⟩
  have hs := a.smooth.cov_smooth ho hX.1 (f.smooth_L.mono hw)
  have hh := r.derivative_value hp hF f.L hV
  rw [hc,a.smooth.cov_compatible f.L
      ((hs.contMDiffAt (ho.mem_nhds hp)).mdifferentiableAt (by simp))
      ((hY.1.contMDiffAt (ho.mem_nhds hp)).mdifferentiableAt (by simp)),Fin.sum_univ_two] at hh
  simp only [value_two,Function.update_self,Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1),
    Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0),V,Matrix.cons_val_zero,
    Matrix.cons_val_one] at hh
  refine hh.trans ?_
  change _ - (bilinear (f.chi p) (f.screen.vectorDerivative f.L X p) (Y p) +
    bilinear (f.chi p) (X p) (f.screen.vectorDerivative f.L Y p)) = _
  rw [f.chi_second_slot ho hw hp hX hY,add_sub_add_right_eq_sub]
  exact f.evolution_pair ho hw hp hX (hY.2 p hp)

theorem evolution (hp : p ∈ U) :
    f.screen.derivative b f.L f.chi p = -f.chiSquare p - f.d p • f.chi p - f.alpha p := by
  letI := tangent_finite A p
  apply Optical.ext
  intro v
  let x := (f.screen.validAt hp).project (v 0)
  let y := (f.screen.validAt hp).project (v 1)
  obtain ⟨D,hd,hdU,X,hpd,hX,hx⟩ := f.screen.local_extension hp x
  obtain ⟨B,hb,hbU,Y,hpb,hY,hy⟩ := f.screen.local_extension hp y
  let r := f.screen.restrict (hd.inter hb) (inter_subset_left.trans hdU)
  have hx' : r.IsVector X := ⟨hX.1.mono inter_subset_left,fun q hq => hX.2 q hq.1⟩
  have hy' : r.IsVector Y := ⟨hY.1.mono inter_subset_right,fun q hq => hY.2 q hq.2⟩
  have hh := f.evolution_test b (hd.inter hb) (inter_subset_left.trans hdU)
    (p := p) ⟨hpd,hpb⟩ hx' hy'
  rw [hx,hy] at hh
  have hm := (f.screen.isForm_derivative f.smooth_L (f.isForm_chi b)).2 p hp
  have hval (F G H : Tensor (TangentSpace A p) 0 2) :
      value (-F - f.d p • G - H) v = -value F v - f.d p * value G v - value H v := by
    simp only [value,map_sub,map_neg,map_smul,smul_eq_mul]
  rw [hval,← hm,← (f.isForm_chiSquare b).2 p hp,← (f.isForm_chi b).2 p hp,
    ← (f.isForm_alpha b).2 p hp]
  simp only [ScreenField.projectForm_value,value_two]
  exact hh

end Curvature.Optical.Phase
