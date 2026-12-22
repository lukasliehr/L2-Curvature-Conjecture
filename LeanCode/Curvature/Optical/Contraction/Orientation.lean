import Curvature.Optical.Contraction.Frame
import Curvature.Optical.Negative.Phase
import Curvature.Bel.ObserverFrame

/-!
# Orienting any screen

Reversing one spatial axis of the four-frame fixes both normal
directions. The two middle columns then give an oriented basis of
the prescribed screen, independently of any chart.
-/

open Module Set TopologicalSpace
open scoped ContDiff Manifold
noncomputable section

namespace Curvature.Optical

open Bel (volume)
open Bel.Null (axis Index)

theorem Screen.Valid.oriented_basis {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {s : Screen V} (hs : s.Valid) (hd : finrank ℝ V = 4)
    (o : Orientation ℝ V Slot) :
    ∃ e : Basis Index ℝ s.plane, Observer.OrthoFrame s.gamma e ∧
      volume s.flat o ![s.T,s.N,(e 0).val,(e 1).val] = 1 := by
  have hn : finrank ℝ s.plane = 2 := by rw [hs.finrank_plane,hd]
  obtain ⟨a,ha⟩ := exists_ortho_frame (B := s.gamma)
    (fun u v => hs.symm u v) hs.positive hn
  obtain ⟨c,hc,ht,hv,_⟩ := Contraction.adapted hs ha hd
  obtain ⟨b,hb₀,hb₃,hb,ho⟩ := Bel.orient_frame hc o
  have h₀ := hb₀.trans ht
  have h₃ := hb₃.trans hv
  have hm (i : Index) : axis b i ∈ s.plane := by
    rw [s.mem,← h₀,← h₃]
    fin_cases i
    · exact ⟨hb 0 1,hb 3 1⟩
    · exact ⟨hb 0 2,hb 3 2⟩
  let v : Index → s.plane := fun i => ⟨_,hm i⟩
  have h (i j : Index) : s.gamma (v i) (v j) = if i = j then 1 else 0 := by
    fin_cases i <;> fin_cases j
    · exact hb 1 1
    · exact hb 1 2
    · exact hb 2 1
    · exact hb 2 2
  have hi : LinearIndependent ℝ v := by
    refine Fintype.linearIndependent_iff.mpr fun t ht i => ?_
    have he := congrArg (s.gamma (v i)) ht
    simpa only [map_sum,map_smul,h,smul_eq_mul,mul_ite,mul_one,mul_zero,
      Fintype.sum_ite_eq,map_zero] using he
  have hcard : Fintype.card Index = finrank ℝ s.plane := by simp [Index,hn]
  let e := basisOfLinearIndependentOfCardEqFinrank hi hcard
  have he : ⇑e = v := coe_basisOfLinearIndependentOfCardEqFinrank _ _
  refine ⟨e,fun i j => by rw [he]; exact h i j,?_⟩
  rw [he,← h₀,← h₃]
  exact (ScreenAlgebra.epsilon_eq hb ho 0 1).trans rfl

namespace Negative

open NormalFoliation

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {I : Opens ℝ} {a : Data (E := E) I M} {O : Set (I × M)}
    (f : Negative a O) {p : I × M}

local notation "A" => 𝓘(ℝ,ℝ × E)

theorem oriented_basis (hp : p ∈ O) (o : Orientation ℝ (TangentSpace A p) Slot) :
    ∃ e : Basis Index ℝ (f.screen.fibre p).plane,
      Observer.OrthoFrame (f.screen.fibre p).gamma e ∧
      volume (a.smooth.flat p) o ![a.T p,f.V p,(e 0).val,(e 1).val] = 1 := by
  letI := tangent_finite A p
  exact (f.screen.validAt hp).oriented_basis
    ((tangent_finrank (I := A) p).trans f.dimension_four) o

end Negative
end Curvature.Optical
