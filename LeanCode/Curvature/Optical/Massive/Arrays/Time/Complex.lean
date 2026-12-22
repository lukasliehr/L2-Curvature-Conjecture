import Curvature.Optical.Massive.Arrays.Time.Commute

/-!
# Realification of the spatial block maps

The real and imaginary parts are a single real square-sum list.
Consequently a real-linear map acting between complex component
spaces need not be complex-linear to commute with the real symbols
in `st:ff110-1:arrays`.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal NNReal Topology Real
noncomputable section

namespace Curvature.Optical.Massive.Arrays

open Sharp (X Cutoff project realProject coordinateLp)
open Sobolev (L2Class)
open Heat.Parameter (Time)
open Split (Source Target split splitPoint split_ae project_split)

attribute [local instance] InnerProductSpace.complexToReal

variable {ι : Type*} [Fintype ι]

theorem split_injective : Function.Injective (split (ι := ι)) := by
  intro u v he
  apply Lp.ext
  have hh := split_ae u
  rw [he] at hh
  filter_upwards [hh.symm.trans (split_ae v)] with x hx
  apply PiLp.ext
  intro i
  apply Complex.ext
  · exact congrArg (fun y : Target ι => y (i,0)) hx
  · exact congrArg (fun y : Target ι => y (i,1)) hx

theorem project_list (C : Cutoff) (j : ℕ) (u : L2Class 2 (Source ι)) :
    project C j u = realProject C j u := by
  apply split_injective
  rw [project_split]
  exact project_map C (splitPoint ι) j u

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [CompleteSpace E] (b : OrthonormalBasis ι ℂ E)

private def readList : E →L[ℝ] Source ι :=
  b.repr.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ

omit [FiniteDimensional ℂ E] [CompleteSpace E] in
private theorem read_injective : Function.Injective
    ((readList b).compLpL 2 (volume : Measure X)) := by
  intro u v he
  apply Lp.ext
  have hh := (readList b).coeFn_compLpL u
  rw [he] at hh
  filter_upwards [hh.symm.trans ((readList b).coeFn_compLpL v)] with x hx
  exact b.repr.injective hx

omit [FiniteDimensional ℂ E] [CompleteSpace E] in
private theorem read_component (i : ι) (u : L2Class 2 E) :
    Split.entry ((readList b).compLpL 2 volume u) i = coordinateLp b i u := by
  apply Lp.ext
  exact (Split.entry_ae _ _).trans (((readList b).coeFn_compLpL u).mono fun _ he =>
    congrArg (fun x : Source ι => x i) he) |>.trans (Sharp.coordinateLp_apply _ _ _).symm

omit [FiniteDimensional ℂ E] in
private theorem read_project (C : Cutoff) (j : ℕ) (u : L2Class 2 E) :
    (readList b).compLpL 2 volume (project C j u) =
      project C j ((readList b).compLpL 2 volume u) := by
  let v := (readList b).compLpL 2 volume u
  let w := (readList b).compLpL 2 volume (project C j u)
  have he (i : ι) : Split.entry w i = Split.entry (project C j v) i := by
    rw [show Split.entry (project C j v) i = project C j (Split.entry v i) from
      Sharp.coordinate_project _ _ _ _ _,show w = _ from rfl,show v = _ from rfl,
      read_component,read_component,Sharp.coordinate_project]
  have hi (i : ι) : ∀ᵐ x ∂volume, w x i = project C j v x i := by
    have hh := Split.entry_ae w i
    rw [he] at hh
    exact hh.symm.trans (Split.entry_ae _ _)
  exact Lp.ext ((ae_all_iff.mpr hi).mono fun _ hx => PiLp.ext hx)

theorem project_realification (C : Cutoff) (j : ℕ) (u : L2Class 2 E) :
    project C j u = realProject C j u := by
  let b₀ := stdOrthonormalBasis ℂ E
  apply read_injective b₀
  rw [read_project,project_list,project_map]

theorem complexX_eq_realX {s : ℝ} (C : Cutoff) (q : Mode) (u : Time s → L2Class 2 E) :
    complexX C q u = realX C q u := by
  simp only [complexX,realX,project_realification]

theorem project_complex_map {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [FiniteDimensional ℂ F] [CompleteSpace F] (C : Cutoff) (D : E →L[ℝ] F)
    (j : ℕ) (u : L2Class 2 E) :
    project C j (D.compLpL 2 volume u) = D.compLpL 2 volume (project C j u) := by
  rw [project_realification,project_realification,project_map]

end Curvature.Optical.Massive.Arrays
