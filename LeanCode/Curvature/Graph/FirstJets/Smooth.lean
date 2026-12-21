import Curvature.Graph.FirstJets.Basic

/-!
# Smooth coefficient maps of the first graph jet

First impose the wave domain, then invert the graph Gram matrix,
and finally take the positive square root of the projected length.
The smooth neighborhood includes a smooth inverse of the label
differential as needed for the higher spatial jets.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.L2Operator Real
noncomputable section

namespace Curvature.Graph.FirstJets
open Sobolev (axis)
open Einstein (point spacetime spacePart Sym Mat admissible)
open RicciCoordinates (form)

def physical : Set Jet := Prod.fst ⁻¹' admissible

def nonsingular : Set Jet := physical ∩ gram ⁻¹' {A | A.det ≠ 0}

def good : Set Jet :=
  (nonsingular ∩ denom ⁻¹' Ioi 0) ∩ {c | c.2.1.IsInvertible}

theorem good_admissible {c : Jet} (h : c ∈ good) : c.1 ∈ admissible := h.1.1.1

theorem good_regular {c : Jet} (h : c ∈ good) : c.1 ∈ Einstein.regular :=
  Einstein.admissible_regular (good_admissible h)

theorem good_invertible {c : Jet} (h : c ∈ good) : c.2.1.IsInvertible := h.2

theorem good_det {c : Jet} (h : c ∈ good) : (gram c).det ≠ 0 := h.1.1.2

theorem good_denom {c : Jet} (h : c ∈ good) : 0 < denom c := h.1.2

theorem physical_open : IsOpen physical := Einstein.isOpen_admissible.preimage continuous_fst

theorem V_physical : ContDiffOn ℝ ∞ (fun c : Jet => V c.1) physical :=
  velocity_smooth.comp contDiffOn_fst (mapsTo_preimage _ _)

theorem E_physical (i : Fin 3) : ContDiffOn ℝ ∞ (fun c => E c i) physical :=
  (Einstein.CanonicalData.sliceIn.contDiff.comp_contDiffOn
    (contDiffOn_snd.fst.clm_apply contDiffOn_const)).add
      ((contDiffOn_snd.snd.clm_apply contDiffOn_const).smul V_physical)

theorem smooth_pair {A : Set Jet} {v w : Jet → Einstein.X}
    (hv : ContDiffOn ℝ ∞ v A) (hw : ContDiffOn ℝ ∞ w A) :
    ContDiffOn ℝ ∞ (fun c => form c.1.val (v c) (w c)) A := by
  simp only [RicciCoordinates.form_apply]
  refine ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => ?_
  exact (Einstein.symmetric_entry contDiffOn_fst i j).mul
    (((contDiffOn_piLp 2).mp hv i).mul ((contDiffOn_piLp 2).mp hw j))

theorem gram_physical : ContDiffOn ℝ ∞ gram physical := by
  let L : (Fin 3 → Fin 3 → ℝ) →L[ℝ] Mat 3 := LinearMap.toContinuousLinearMap {
    toFun := Matrix.of
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  exact L.contDiff.comp_contDiffOn (f := fun c i j => form c.1.val (E c i) (E c j))
    (contDiffOn_pi.mpr fun i => contDiffOn_pi.mpr fun j =>
      smooth_pair (E_physical i) (E_physical j))

theorem nonsingular_open : IsOpen nonsingular :=
  gram_physical.continuousOn.isOpen_inter_preimage physical_open
    (Einstein.matrix_inverse_smooth (Fin 3)).1

theorem inverse_nonsingular : ContDiffOn ℝ ∞ (fun c => (gram c)⁻¹) nonsingular :=
  (Einstein.matrix_inverse_smooth (Fin 3)).2.1.comp (gram_physical.mono inter_subset_left)
    inter_subset_right

theorem W_nonsingular : ContDiffOn ℝ ∞ W nonsingular := by
  apply (V_physical.mono inter_subset_left).sub
  refine ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => ?_
  have hi := (Einstein.entry 3 i j).contDiff.comp_contDiffOn inverse_nonsingular
  exact (hi.mul ((smooth_pair (E_physical j) V_physical).mono inter_subset_left)).smul
    ((E_physical i).mono inter_subset_left)

theorem denom_nonsingular : ContDiffOn ℝ ∞ denom nonsingular :=
  (smooth_pair W_nonsingular W_nonsingular).neg

theorem good_open : IsOpen good := by
  have ho : IsOpen {L : X →L[ℝ] X | L.IsInvertible} := ContinuousLinearEquiv.isOpen
  exact (denom_nonsingular.continuousOn.isOpen_inter_preimage nonsingular_open isOpen_Ioi).inter
    (ho.preimage continuous_snd.fst)

theorem V_smooth : ContDiffOn ℝ ∞ (fun c : Jet => V c.1) good :=
  V_physical.mono fun _ h => h.1.1.1

theorem E_smooth (i : Fin 3) : ContDiffOn ℝ ∞ (fun c => E c i) good :=
  (E_physical i).mono fun _ h => h.1.1.1

theorem gram_smooth : ContDiffOn ℝ ∞ gram good := gram_physical.mono fun _ h => h.1.1.1

theorem inverse_smooth : ContDiffOn ℝ ∞ (fun c => (gram c)⁻¹) good :=
  inverse_nonsingular.mono fun _ h => h.1.1

theorem W_smooth : ContDiffOn ℝ ∞ W good := W_nonsingular.mono fun _ h => h.1.1

theorem N_smooth : ContDiffOn ℝ ∞ N good :=
  (((denom_nonsingular.mono (show good ⊆ nonsingular from fun _ h => h.1.1)).sqrt
    (fun _ h => (good_denom h).ne')).inv
      (fun _ h => (Real.sqrt_pos.mpr (good_denom h)).ne')).smul W_smooth

theorem P_inverse_smooth : ContDiffOn ℝ ∞ (fun c : Jet => c.2.1.inverse) good := by
  apply good_open.contDiffOn_iff.mpr
  intro c hc
  exact (good_invertible hc).contDiffAt_map_inverse.comp c contDiffAt_snd.fst

theorem M_inverse_smooth : ContDiffOn ℝ ∞ (fun c : Jet => c.1.val⁻¹) good :=
  Einstein.inverse_smooth.comp contDiffOn_fst (fun _ h => good_regular h)

end Curvature.Graph.FirstJets
