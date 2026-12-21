import Curvature.Parabolic.Background.Bochner
import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.MeasureTheory.Function.L2Space

/-!
# The time path, spatial lift and velocity

Definition `st:parabolic:energy-space`. Work over the open
time interval for both L² fields, and on the closed interval
for the continuous path. The endpoint maps are parameters.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology Real
noncomputable section

namespace Curvature.Parabolic.Energy

variable {T : ℝ} {𝕜 X Y Z : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]
    (hT : 0 < T) (i : Y →L[𝕜] X) (j : Z →L[𝕜] Y)

def μ (T : ℝ) : Measure ℝ := volume.restrict (Ioo 0 T)

instance (T : ℝ) : IsFiniteMeasure (μ T) := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne

abbrev Times (T : ℝ) := Icc (0:ℝ) T
abbrev Square (T : ℝ) (X : Type*) [NormedAddCommGroup X] := Lp X 2 (μ T)
abbrev Triple (T : ℝ) (X Y Z : Type*) [NormedAddCommGroup X]
    [NormedAddCommGroup Y] [NormedAddCommGroup Z] :=
  WithLp 1 (C(Times T,Y) × WithLp 1 (Square T Z × Square T X))

def start (hT : 0 < T) : Times T := ⟨0,left_mem_Icc.mpr hT.le⟩

def primitive (v : Square T X) (t : Times T) := ∫ r in Ioo 0 t.val, v r

theorem measure_le (t : Times T) : volume.restrict (Ioo 0 t.val) ≤ μ T :=
  Measure.restrict_mono_set _ (Ioo_subset_Ioo_right t.property.2)

omit [NormedSpace 𝕜 X] [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X] in
theorem integrable (v : Square T X) : Integrable v (μ T) := (Lp.memLp v).integrable (by norm_num)

omit [NormedSpace 𝕜 X] [IsScalarTower ℝ 𝕜 X] in
theorem primitive_eq (v : Square T X) (t : Times T) :
    primitive v t = ∫ r in (0:ℝ)..t.val, v r := by
  rw [primitive,intervalIntegral.integral_of_le t.property.1,
    Measure.restrict_congr_set Ioo_ae_eq_Ioc]

omit [NormedSpace 𝕜 X] [IsScalarTower ℝ 𝕜 X] in
theorem primitive_add (v w : Square T X) (t : Times T) :
    primitive (v+w) t = primitive v t + primitive w t := by
  rw [primitive,primitive,primitive,← integral_add ((integrable v).mono_measure (measure_le t))
    ((integrable w).mono_measure (measure_le t))]
  exact integral_congr_ae ((Lp.coeFn_add v w).filter_mono (ae_mono (measure_le t)))

theorem primitive_smul (c : 𝕜) (v : Square T X) (t : Times T) :
    primitive (c • v) t = c • primitive v t := by
  rw [primitive,primitive,← integral_smul]
  exact integral_congr_ae ((Lp.coeFn_smul c v).filter_mono (ae_mono (measure_le t)))

def space : Submodule 𝕜 (Triple T X Y Z) where
  carrier := {u | (∀ᵐ r ∂μ T, ∀ hr : r ∈ Icc 0 T, j (u.snd.fst r) = u.fst ⟨r,hr⟩) ∧
    ∀ t : Times T, i (u.fst t) = i (u.fst (start hT)) + primitive u.snd.snd t}
  zero_mem' := by
    constructor
    · change ∀ᵐ r ∂μ T, ∀ _ : r ∈ Icc 0 T, j ((0 : Square T Z) r) = 0
      filter_upwards [Lp.coeFn_zero Z 2 (μ T)] with r hr h
      rw [hr,Pi.zero_apply,map_zero]
    · intro t
      have hh : primitive (0 : Square T X) t = 0 :=
        integral_eq_zero_of_ae ((Lp.coeFn_zero X 2 (μ T)).filter_mono (ae_mono (measure_le t)))
      change i 0 = i 0 + primitive (0 : Square T X) t
      rw [hh,add_zero]
  add_mem' := by
    rintro u v ⟨hu,hu'⟩ ⟨hv,hv'⟩
    constructor
    · filter_upwards [hu,hv,Lp.coeFn_add u.snd.fst v.snd.fst] with r hr hs he ht
      change j ((u.snd.fst + v.snd.fst) r) = u.fst ⟨r,ht⟩ + v.fst ⟨r,ht⟩
      rw [he,Pi.add_apply,map_add,hr ht,hs ht]
    · intro t
      change i (u.fst t + v.fst t) =
        i (u.fst (start hT) + v.fst (start hT)) + primitive (u.snd.snd+v.snd.snd) t
      rw [map_add,map_add,hu' t,hv' t,primitive_add,add_add_add_comm]
  smul_mem' := by
    rintro c u ⟨hu,hu'⟩
    constructor
    · filter_upwards [hu,Lp.coeFn_smul c u.snd.fst] with r hr he ht
      change j ((c • u.snd.fst) r) = c • u.fst ⟨r,ht⟩
      rw [he,Pi.smul_apply,map_smul,hr ht]
    · intro t
      change i (c • u.fst t) = i (c • u.fst (start hT)) + primitive (c • u.snd.snd) t
      rw [map_smul,map_smul,hu' t,smul_add,primitive_smul]

variable {hT i j}

def path (u : space hT i j) := u.val.fst
def lift (u : space hT i j) := u.val.snd.fst
def velocity (u : space hT i j) := u.val.snd.snd
def initial (u : space hT i j) := path u (start hT)

theorem norm_eq (u : space hT i j) : ‖u‖ = ‖path u‖ + (‖lift u‖ + ‖velocity u‖) :=
  (WithLp.prod_norm_eq_of_L1 u.val).trans
    (congrArg (‖u.val.fst‖ + ·) (WithLp.prod_norm_eq_of_L1 u.val.snd))

theorem compatibility (u : space hT i j) :
    ∀ᵐ r ∂μ T, ∀ hr : r ∈ Icc 0 T, j (lift u r) = path u ⟨r,hr⟩ := u.property.1

theorem identity (u : space hT i j) (t : Times T) :
    i (path u t) = i (initial u) + ∫ r in (0:ℝ)..t.val, velocity u r := by
  rw [← primitive_eq]
  exact u.property.2 t

def zero (hT : 0 < T) (i : Y →L[𝕜] X) (j : Z →L[𝕜] Y) :
    Submodule 𝕜 (space hT i j) where
  carrier := {u | initial u = 0}
  zero_mem' := rfl
  add_mem' {u v} hu hv := show initial u + initial v = 0 by rw [hu,hv,add_zero]
  smul_mem' c u hu := show c • initial u = 0 by rw [hu,smul_zero]

end Curvature.Parabolic.Energy
