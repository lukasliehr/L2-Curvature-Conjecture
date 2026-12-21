import Curvature.Initial.ConnectionTrace.Array
import Curvature.Initial.Continuity.Trace

/-!
# Upward normal and tangential second form

The second form in `st:x3-067:connection-trace` is measured after
orthogonal projection in each ambient argument. Its norm therefore
agrees with the norm used on graph prefixes, even at their caps.
-/

open Set Matrix
open scoped Matrix.Norms.Frobenius ContDiff RealInnerProductSpace Real
noncomputable section

namespace Curvature.Initial.ConnectionTrace

open Parabolic.Graph
open RicciCoordinates (Mat form grad)
open Sobolev (axis Domain)
open SpatialBounds (partialLength gammaChange gammaConnection induced Bγ)

open Continuity (frame projected norm₂)

def shape (g : Field) (f : Label → ℝ) (w : Label) :=
  norm₂ (g (Φ f w)) (fun u v =>
    form (theta g f w) (projected g f w u) (projected g f w v))

theorem shape_eq {g k : Field} {f dt : Label → ℝ} {w : Label} {b : ℝ}
    (h : Continuity.Prefix b f dt) (hd : Local.SmoothData g k) (hw : w ∈ Continuity.box b) :
    shape g f w = SpatialBounds.thetaSize h.cap g f dt w := by
  unfold shape SpatialBounds.thetaSize
  exact congrArg (norm₂ _) (funext fun u => funext fun v => (h.theta_projected hd hw u v).symm)

variable {G : Mat 3} {p : Plane}

theorem X_sq (hs : ‖p‖ ≤ 1) (i : Fin 2) : ‖X p i‖ ^ 2 ≤ 2 := by
  rw [X,point_norm_sq,Sobolev.norm_axis]
  have hi : |p i| ≤ 1 := (PiLp.norm_apply_le p i).trans hs
  nlinarith [(abs_le.mp hi).1,(abs_le.mp hi).2]

theorem X_le (hs : ‖p‖ ≤ 1) (i : Fin 2) : ‖X p i‖ ≤ 2 :=
  le_of_sq_le_sq ((X_sq hs i).trans (by norm_num)) (by norm_num)

theorem tangent_sq (h : EntireGraph.Comparable G) (hs : ‖p‖ ≤ 1) (i : Fin 2) :
    form G (X p i) (X p i) ≤ 4 :=
  (h _).2.trans (by linarith [X_sq hs i])

theorem cross (hp : G.PosDef) (h : EntireGraph.Comparable G) (hs : ‖p‖ ≤ 1)
    {v : Ambient} (hv : form G v v ≤ 2) (i : Fin 2) : |form G v (X p i)| ≤ 3 := by
  have hn (u) : 0 ≤ form G u u := le_trans (by positivity) (h u).1
  have ha := hn (v + X p i)
  have hb := hn (v - X p i)
  have he := RicciCoordinates.form_symm (Matrix.isHermitian_iff_isSymm.mp hp.isHermitian)
    (X p i) v
  simp only [map_add,_root_.add_apply,map_sub,_root_.sub_apply,he] at ha hb
  exact abs_le.mpr ⟨by linarith [tangent_sq h hs i],by linarith [tangent_sq h hs i]⟩

theorem weight_le (hp : G.PosDef) (h : EntireGraph.Comparable G) (hs : ‖p‖ ≤ 1) :
    W G p ≤ 2 := by
  apply le_of_sq_le_sq _ (by norm_num)
  rw [W_sq hp]
  refine (le_abs_self _).trans ((form_bound _ _ _).trans
    ((mul_le_mul_of_nonneg_right (inv_bound hp fun v => (h v).1) (by positivity)).trans ?_))
  rw [← sq,q,point_norm_sq,norm_neg]
  nlinarith [norm_nonneg p]

theorem upward (hp : G.PosDef) (p : Plane) : 0 < form G (N G p) (axis 2) := by
  change 0 < form G (N G p) (axis (Fin.last 2))
  rw [form_N_vertical hp]
  exact inv_pos.mpr (W_pos hp _)

theorem theta_bound {g : Field} {f : Label → ℝ} {w : Label}
    (hp : ∀ x, (g x).PosDef) (h : EntireGraph.Comparable (g (Φ f w)))
    (hs : ‖slope f w‖ ≤ 1) (i j : Fin 2) :
    |theta g f w i j| ≤ 81 * shape g f w := by
  let A := g (Φ f w)
  let e := frame A
  let T := form (theta g f w)
  let P := projected g f w
  let a (l : Fin 2) (r : Fin 3) := form A (e r) (X (slope f w) l)
  have ha (l r) : |a l r| ≤ 3 := by
    refine cross (hp _) h hs ?_ l
    change form A (frame A r) (frame A r) ≤ 2
    have hu : A.PosDef := hp _
    rw [frame,Continuity.frame_pairing hu,real_inner_self_eq_norm_sq,Sobolev.norm_axis]
    norm_num
  have hr (l : Fin 2) : ∑ r, a l r • P (e r) = axis l := by
    simp only [← map_smul,← map_sum,a,e,Continuity.frame_resolution (show A.PosDef from hp _)]
    exact Continuity.projected_X hp _
  have ht (r s) : |T (P (e r)) (P (e s))| ≤ shape g f w := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [sq_abs]
    refine le_trans (Finset.single_le_sum (f := fun b => T (P (e r)) (P (e b)) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ s)) ?_
    exact Finset.single_le_sum (f := fun c => ∑ b, T (P (e c)) (P (e b)) ^ 2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ r)
  have he : theta g f w i j = T (axis i) (axis j) := (RicciCoordinates.form_axis _ i j).symm
  rw [he,← hr i,← hr j]
  simp only [map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,smul_eq_mul,Finset.mul_sum]
  have hb (r s : Fin 3) :
      |a j s * (a i r * T (P (e r)) (P (e s)))| ≤ 3 * (3 * shape g f w) := by
    rw [abs_mul,abs_mul]
    exact mul_le_mul (ha _ _) (mul_le_mul (ha _ _) (ht _ _) (abs_nonneg _) (by norm_num))
      (by positivity) (by norm_num)
  refine (sum_bound fun s => sum_bound (fun r => hb r s)).trans_eq ?_
  push_cast; ring

end Curvature.Initial.ConnectionTrace
