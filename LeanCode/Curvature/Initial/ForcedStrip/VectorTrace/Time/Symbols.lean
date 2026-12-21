import Curvature.Initial.ForcedStrip.LapseMultipliers
import Curvature.Initial.ForcedStrip.Measurable

/-!
# Cartesian symbols and differentiation along the strip normal

In the time estimate of `st:initial-angular:vector-trace-prop`, the
entries of the normal connection matrix are scalar fields. Use the
fixed Cartesian frame to relate them to precisely the symbols in (L4).
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius Real
noncomputable section

namespace Curvature.Initial.ForcedStrip.VectorTrace.Time
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (Γ form field)
open Continuity (frame length)
open Low (symbols symbolLength)
open Sobolev (sum_coord_axis axis classicalGradient)
open LapseMultipliers (length_sq)

variable {T : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    (h : Datum T CL ε g k F) {x : Ambient}

def entry (F : Phase) (g : Field) (w : Sphere) (i j : Fin 3) (x : Ambient) :=
  Chart.christoffel (field g) x (F.N g w x) (axis j) i

theorem on_axes (x u v : Ambient) (i : Fin 3) (g : Field) :
    Chart.christoffel (field g) x u v i =
      ∑ j, v j * (Chart.christoffel (field g) x u (axis j) i) := by
  let L : Ambient →L[ℝ] ℝ := (EuclideanSpace.proj i).comp (Chart.christoffel (field g) x u)
  change L v = ∑ j, v j * L (axis j)
  conv_lhs => rw [← sum_coord_axis v]
  simp only [map_sum,map_smul,smul_eq_mul]

theorem sum_le {v : Fin 3 → ℝ} {A : ℝ} (hv : ∀ i, |v i| ≤ A) : |∑ i, v i| ≤ 3 * A := by
  refine (Finset.abs_sum_le_sum_abs ..).trans
    ((Finset.sum_le_sum (s := Finset.univ) fun i _ => hv i).trans_eq ?_)
  simp

include h

theorem gamma (x : Ambient) (i j l : Fin 3) :
    Chart.christoffel (field g) x (axis j) (axis l) i = Γ g i j l x :=
  (RicciCoordinates.Γ_chart (Local.of_radius h.ambient.data).patch.metric₂
    h.ambient.data.metric.contDiffOn (mem_univ x) i j l).symm

theorem symbols_smooth : ContDiff ℝ ∞ (symbols g) := by
  refine (contDiff_piLp 2).mpr ?_
  rintro ⟨i,j,l⟩
  simp only [Low.symbols_apply,← gamma h]
  have hc := contDiffOn_univ.mp (Local.of_radius h.ambient.data).patch.chart.smooth_christoffel
  exact (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp
    ((hc.clm_apply contDiff_const).clm_apply contDiff_const)

theorem gamma_first (x u : Ambient) (i j : Fin 3) :
    Chart.christoffel (field g) x u (axis j) i = ∑ l, u l * Γ g i l j x := by
  let L : Ambient →L[ℝ] ℝ :=
    (EuclideanSpace.proj i).comp ((Chart.christoffel (field g) x).flip (axis j))
  simp_rw [← gamma h]
  change L u = ∑ l, u l * L (axis l)
  conv_lhs => rw [← sum_coord_axis u]
  simp only [map_sum,map_smul,smul_eq_mul]

theorem entry_regular (w : Sphere) (i j : Fin 3) : Regular (F.S w) (entry F g w i j) :=
  (((h.ambient.joint_connection F).apply (h.inverse.joint_N h.ambient)).apply
    (JointRegular.constant (axis j))).restrict w |>.post (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

theorem component (x v : Ambient) (i : Fin 3) : |v i| ≤ 2 * length (g x) v := by
  refine (PiLp.norm_apply_le v i).trans ?_
  apply le_of_sq_le_sq _ (show 0 ≤ 2 * length (g x) v from mul_nonneg (by norm_num)
    (Real.sqrt_nonneg _))
  rw [mul_pow,length_sq (h.ambient.data.positive x)]
  nlinarith [(h.ambient.elliptic x v).1]

theorem frame_component (x : Ambient) (a i : Fin 3) : |frame (g x) a i| ≤ 2 := by
  have he : length (g x) (frame (g x) a) = 1 := by
    rw [length,frame,Continuity.frame_pairing (h.ambient.data.positive _),
      real_inner_self_eq_norm_sq,Sobolev.norm_axis,one_pow,Real.sqrt_one]
  simpa only [he,mul_one] using component h x (frame (g x) a) i

theorem normal_component (hx : x ∈ F.S w) (i : Fin 3) : |F.N g w x i| ≤ 2 := by
  have he : length (g x) (F.N g w x) = 1 := by
    rw [length,h.inverse.unit h.ambient.data.positive w hx,Real.sqrt_one]
  simpa only [he,mul_one] using component h x (F.N g w x) i

omit h in
theorem gamma_le (g : Field) (x : Ambient) (i j l : Fin 3) :
    |Γ g i j l x| ≤ symbolLength g x :=
  PiLp.norm_apply_le (symbols g x) (i,j,l)

theorem gamma_axis (x v : Ambient) (hv : ∀ i, |v i| ≤ 2) (i j : Fin 3) :
    |Chart.christoffel (field g) x v (axis j) i| ≤ 6 * symbolLength g x := by
  rw [gamma_first h]
  refine (sum_le (A := 2 * symbolLength g x) fun l => ?_).trans_eq (by ring)
  rw [abs_mul]
  exact mul_le_mul (hv l) (gamma_le g x i l j) (abs_nonneg _) (by norm_num)

theorem entry_le (hx : x ∈ F.S w) (i j : Fin 3) :
    |entry F g w i j x| ≤ 6 * symbolLength g x :=
  gamma_axis h x _ (normal_component h hx) i j

theorem gamma_deriv (hx : x ∈ F.S w) (i j l a : Fin 3) :
    |fderivWithin ℝ (Γ g i l j) (F.S w) x (frame (g x) a)| ≤
      6 * ‖classicalGradient (symbols g) x‖ := by
  let L : Low.Symbols →L[ℝ] ℝ := EuclideanSpace.proj (i,l,j)
  have he : Γ g i l j = L ∘ symbols g := rfl
  have hd := L.hasFDerivAt.comp x ((symbols_smooth h).differentiable (by simp) x).hasFDerivAt
  rw [he,hd.hasFDerivWithinAt.fderivWithin (F.unique w x hx)]
  conv_lhs => rw [← sum_coord_axis (frame (g x) a)]
  simp only [map_sum,map_smul,smul_eq_mul,ContinuousLinearMap.comp_apply]
  refine (sum_le (A := 2 * ‖classicalGradient (symbols g) x‖) fun r => ?_).trans_eq (by ring)
  rw [abs_mul]
  refine mul_le_mul (frame_component h x a r) ?_ (abs_nonneg _) (by norm_num)
  exact (PiLp.norm_apply_le (fderiv ℝ (symbols g) x (axis r)) (i,l,j)).trans
    (PiLp.norm_apply_le (classicalGradient (symbols g) x) r)

end Curvature.Initial.ForcedStrip.VectorTrace.Time
