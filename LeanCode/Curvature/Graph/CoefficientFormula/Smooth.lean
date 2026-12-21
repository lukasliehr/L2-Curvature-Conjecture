import Curvature.Graph.CoefficientFormula.Maps
import Curvature.Graph.FirstJets.Smooth

/-!
# Smooth coefficient maps on the common first-jet domain

The maps in `st:fd030-3:coefficients` are smooth with values in
spaces of continuous linear maps. The common compact set can
therefore be used before choosing any height function.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.L2Operator
open scoped Curvature.Graph.SpatialFlow
noncomputable section

namespace Curvature.Graph.CoefficientFormula

open Sobolev (axis)
open Einstein (point Sym)
open FirstJets (Jet E N V U gram good)
set_option synthInstance.maxHeartbeats 130000
set_option synthInstance.maxSize 512

open FirstJets (N_smooth E_smooth V_smooth)

theorem label_smooth (i : Fin 3) : ContDiffOn ℝ ∞ (fun c => label c i) good :=
  up.contDiff.comp_contDiffOn (contDiffOn_snd.fst.clm_apply contDiffOn_const)

theorem mixed_smooth (m : MSpace) {w : Jet → Einstein.X}
    (hw : ContDiffOn ℝ ∞ w good) : ContDiffOn ℝ ∞ (fun c => mixed c m (w c)) good := by
  have hd : ContDiffOn ℝ ∞ (fun c : Jet => fderiv ℝ U c.1) good :=
    (FirstJets.U_smooth.fderiv_of_isOpen Einstein.isOpen_admissible (m := ∞) (by simp)).comp
      contDiffOn_fst (fun _ hx => FirstJets.good_admissible hx)
  exact up.contDiff.comp_contDiffOn (hd.clm_apply (m.contDiff.comp_contDiffOn hw))

theorem connection_smooth (m : MSpace) (i j : Fin 3) :
    ContDiffOn ℝ ∞ (fun c => connection c m i j) good := by
  have hh : ContDiffOn ℝ ∞ (fun _ : Jet => Chart.koszul (form.comp m)) good := contDiffOn_const
  exact ((hh.clm_apply (E_smooth i)).clm_apply (E_smooth j)).clm_apply N_smooth

theorem component_smooth (i j : Fin 3) (z : Raw) :
    ContDiffOn ℝ ∞ (fun c => component c i j z) good := by
  have hg : ContDiffOn ℝ ∞ (fun c : Jet => form c.1) good :=
    form.contDiff.comp_contDiffOn contDiffOn_fst
  have hs : ContDiffOn ℝ ∞ (fun c : Jet => up (c.2.1 (z.2.1 (axis i) (axis j)))) good :=
    up.contDiff.comp_contDiffOn (contDiffOn_snd.fst.clm_apply contDiffOn_const)
  have hp (k) : ContDiffOn ℝ ∞ (fun c : Jet => c.2.2 (axis k)) good :=
    contDiffOn_snd.snd.clm_apply contDiffOn_const
  have hv := ((((V_smooth.const_smul (z.1 (axis i) (axis j))).add hs).add
    ((hp j).smul (mixed_smooth z.2.2 (label_smooth i)))).add
    ((hp i).smul (mixed_smooth z.2.2 (label_smooth j)))).add
    (((hp i).mul (hp j)).smul (mixed_smooth z.2.2 V_smooth))
  exact ((hg.clm_apply N_smooth).clm_apply hv).add (connection_smooth _ _ _)

scoped instance : NormedAddCommGroup (Raw →L[ℝ] FormArray) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := Raw) (F := FormArray)
scoped instance : NormedSpace ℝ (Raw →L[ℝ] FormArray) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ) (E := Raw) (F := FormArray)

scoped instance : NormedAddCommGroup (Raw →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := Raw) (F := ℝ)
scoped instance : NormedSpace ℝ (Raw →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ) (E := Raw) (F := ℝ)

scoped instance : NormedAddCommGroup (Hess →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := Hess) (F := ℝ)
scoped instance : NormedSpace ℝ (Hess →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ) (E := Hess) (F := ℝ)

scoped instance : NormedAddCommGroup (RSpace →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := RSpace) (F := ℝ)
scoped instance : NormedSpace ℝ (RSpace →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ) (E := RSpace) (F := ℝ)

scoped instance : NormedAddCommGroup (MSpace →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := MSpace) (F := ℝ)
scoped instance : NormedSpace ℝ (MSpace →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ) (E := MSpace) (F := ℝ)

set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

theorem untraced_smooth : ContDiffOn ℝ ∞ untraced good := by
  refine (contDiffOn_clm_apply (𝕜 := ℝ) (E := Raw) (F := FormArray) (s := good) (f := untraced) (n := ∞)).mpr fun z => ?_
  exact (contDiffOn_piLp 2).mpr fun a => component_smooth a.1 a.2 z

theorem traced_smooth : ContDiffOn ℝ ∞ traced good := by
  refine (contDiffOn_clm_apply (𝕜 := ℝ) (E := Raw) (F := ℝ) (s := good) (f := traced) (n := ∞)).mpr fun z => ?_
  simp_rw [traced_apply,untraced_apply]
  exact ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
    ((Einstein.entry 3 i j).contDiff.comp_contDiffOn FirstJets.inverse_smooth).mul (component_smooth i j z)

theorem A_smooth : ContDiffOn ℝ ∞ A good := by
  refine (contDiffOn_clm_apply (𝕜 := ℝ) (E := Hess) (F := ℝ) (s := good) (f := A) (n := ∞)).mpr fun h => ?_
  exact (contDiffOn_clm_apply (𝕜 := ℝ) (E := Raw) (F := ℝ) (s := good)
    (f := traced) (n := ∞)).mp traced_smooth (h,0,0)

theorem B_smooth : ContDiffOn ℝ ∞ B good := by
  refine (contDiffOn_clm_apply (𝕜 := ℝ) (E := RSpace) (F := ℝ) (s := good) (f := B) (n := ∞)).mpr fun h => ?_
  exact (contDiffOn_clm_apply (𝕜 := ℝ) (E := Raw) (F := ℝ) (s := good)
    (f := traced) (n := ∞)).mp traced_smooth (0,h,0)

theorem C_smooth : ContDiffOn ℝ ∞ C good := by
  refine (contDiffOn_clm_apply (𝕜 := ℝ) (E := MSpace) (F := ℝ) (s := good) (f := C) (n := ∞)).mpr fun h => ?_
  exact (contDiffOn_clm_apply (𝕜 := ℝ) (E := Raw) (F := ℝ) (s := good)
    (f := traced) (n := ∞)).mp traced_smooth (0,0,h)


end Curvature.Graph.CoefficientFormula
