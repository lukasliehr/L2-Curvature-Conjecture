import Curvature.Graph.Strip

/-!
# Norms for the derivatives of the metric and velocity

Use the operator norm on symmetric matrices in every nested space
of continuous linear maps. The instances are scoped to this namespace.
-/

open scoped ContDiff Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.Graph.SpatialFlow

open Harmonic (X)
open Einstein (Sym)

abbrev EndX := X →L[ℝ] X
abbrev Hessian := X →L[ℝ] EndX
abbrev Input := Einstein.Sym 4 × EndX
abbrev DG := Einstein.X →L[ℝ] Einstein.Sym 4
abbrev DDG := Einstein.X →L[ℝ] DG

scoped instance : NormedAddCommGroup DG :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := Einstein.X) (F := Sym 4)
scoped instance : NormedSpace ℝ DG :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ) (E := Einstein.X) (F := Sym 4)

scoped instance : NormedAddCommGroup DDG :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := Einstein.X) (F := DG)
scoped instance : NormedSpace ℝ DDG :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ) (E := Einstein.X) (F := DG)

scoped instance : NormedAddCommGroup (Sym 4 →L[ℝ] X) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := Sym 4) (F := X)
scoped instance : NormedSpace ℝ (Sym 4 →L[ℝ] X) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ) (E := Sym 4) (F := X)

scoped instance : NormedAddCommGroup (Sym 4 →L[ℝ] Sym 4 →L[ℝ] X) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := Sym 4) (F := Sym 4 →L[ℝ] X)
scoped instance : NormedSpace ℝ (Sym 4 →L[ℝ] Sym 4 →L[ℝ] X) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ) (E := Sym 4) (F := Sym 4 →L[ℝ] X)

end Curvature.Graph.SpatialFlow
