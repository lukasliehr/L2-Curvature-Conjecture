import Curvature.Initial.Bounds.Geometry
import Curvature.Initial.Bounds.Profiles
import Curvature.Optical.PreparedInitial.Exterior

/-!
# Signed phases and amplitudes

Definition 66.1, `st:initial-bounds:setting` (2)–(5),(7). Use the same
phase and metric in the two directions and in the scalar profiles.
Only the auxiliary metric is part of this datum. The inverse map
can use a different physical metric.
-/

open Filter MeasureTheory Set Matrix Manifold
open scoped ENNReal Real ContDiff Topology Manifold RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.Bounds
open Inversion (X Seed Sign p q c G)
open Angular (Sphere)
open Parabolic.Graph (Field form_inner form_one)
open Optical.NormalData (plus minus column_apply)

structure Prepared (ε R₀ : ℝ) (g : Field) (u : Seed) : Prop where
  size : ε ∈ Ioc (0:ℝ) 1
  data : Inversion.Data g g u R₀

def r (u : Seed) (σ : Sign) (z : X × Sphere) := q u σ z - z.2.val

namespace Prepared
variable {ε R₀ : ℝ} {g : Field} {u : Seed} (d : Prepared ε R₀ g u)
    (σ : Sign) (w : Sphere) (x : X)

include d in
theorem regular : Regular g u :=
  ⟨d.data.background,d.data.smooth,d.data.regular⟩

include d in
theorem signed : Regular g (p u σ) :=
  ⟨d.data.background,Inversion.p_smooth d.data σ,Inversion.p_regular d.data σ⟩

abbrev phase := (d.signed σ).phase w
abbrev a := (d.phase σ w).a x
abbrev N := (d.phase σ w).N x
abbrev grad := (d.signed σ).cartesian.grad (d.phase σ w).u x

theorem lower_grad :
    euclideanOperator (g x) (d.grad σ w x) = q u σ (x,w) := by
  apply ext_inner_left ℝ
  intro v
  rw [← form_inner,RicciCoordinates.form_symm
    (isHermitian_iff_isSymm.mp (d.data.background.positive x).isHermitian),real_inner_comm,
    q,column_apply]
  exact (d.signed σ).cartesian.gradient_pair (mem_univ x) _ _

theorem grad_eq : d.grad σ w x = euclideanOperator (G g x) (q u σ (x,w)) := by
  rw [← d.lower_grad,← euclideanOperator_mul,G,Matrix.nonsing_inv_mul _
    (isUnit_iff_ne_zero.mpr (d.data.background.positive x).det_pos.ne'),euclideanOperator_one]

theorem c_eq : c g u σ (x,w) = (d.a σ w x)⁻¹ := by
  change √(RicciCoordinates.form (G g x) (q u σ (x,w)) (q u σ (x,w))) =
    ((√(RicciCoordinates.form (g x) (d.grad σ w x) (d.grad σ w x)))⁻¹)⁻¹
  rw [inv_inv,form_inner,form_inner,d.lower_grad,real_inner_comm,d.grad_eq]

theorem N_eq : d.N σ w x = (c g u σ (x,w))⁻¹ • d.grad σ w x := by
  rw [d.c_eq,inv_inv]
  rfl

theorem q_eq (i : Fin 3) :
    q u σ (x,w) i = (d.a σ w x)⁻¹ * euclideanOperator (g x) (d.N σ w x) i := by
  rw [d.N_eq,map_smul,d.lower_grad,PiLp.smul_apply,smul_eq_mul,← d.c_eq,
    mul_inv_cancel_left₀ (Inversion.c_pos d.data d.data.background σ (x,w)).ne']

theorem plus_fields :
    d.a plus w x = d.regular.a w x ∧ d.N plus w x = d.regular.N w x := by
  have he (v : Seed) (hv : Regular g v) (he : v = u) :
      hv.a w x = d.regular.a w x ∧ hv.N w x = d.regular.N w x := by
    subst v
    exact ⟨rfl,rfl⟩
  exact he _ (d.signed plus) (Optical.NormalData.signed_plus u)

theorem minus_grad : d.grad minus w x = -d.regular.cartesian.grad
    (fun y => u (y,-w)) x := by
  change (RicciCoordinates.form (g x)).inverse
    (fderiv ℝ (fun y => p u minus (y,w)) x) = _
  rw [p,Optical.NormalData.signed_minus,fderiv_fun_neg,map_neg]
  rfl

theorem minus_fields :
    d.a minus w x = d.regular.a (-w) x ∧ d.N minus w x = -d.regular.N (-w) x := by
  have ha : d.a minus w x = d.regular.a (-w) x := by
    change (√(RicciCoordinates.form (g x) (d.grad minus w x) (d.grad minus w x)))⁻¹ = _
    rw [d.minus_grad,map_neg,map_neg,_root_.neg_apply,neg_neg]
    rfl
  refine ⟨ha,?_⟩
  change d.a minus w x • d.grad minus w x = _
  rw [d.minus_grad,ha,smul_neg]
  rfl

theorem minus_level (s : ℝ) :
    (d.phase minus w).level s = (d.regular.phase (-w)).level (-s) := by
  ext y
  change (y ∈ univ ∧ p u minus (y,w) = s) ↔ (y ∈ univ ∧ u (y,-w) = -s)
  rw [p,Optical.NormalData.signed_minus,neg_eq_iff_eq_neg]

include d in
theorem q_exterior {x : X} (hx : R₀ ≤ ‖x‖) : q u σ (x,w) = w.val := by
  have hm : x ∈ closure (Metric.closedBall (0:X) R₀)ᶜ := by
    rw [closure_compl,interior_closedBall _ (zero_lt_one.trans_le d.data.radius).ne']
    simpa [Metric.mem_ball] using hx
  have hf : Optical.PreparedInitial.AffineOutside (p u σ) (Metric.closedBall 0 R₀) :=
    fun y hy => Inversion.p_exterior d.data σ
      ((lt_of_not_ge (fun h => hy (mem_closedBall_zero_iff.mpr h))).le)
  have he : EqOn (fun y => q u σ (y,w)) (fun _ => w.val) (Metric.closedBall (0:X) R₀)ᶜ := by
    intro y hy
    change q u σ (y,w) = w.val
    apply ext_inner_right ℝ
    intro v
    rw [q,column_apply,(Optical.PreparedInitial.spatial_exterior (isCompact_closedBall _ _)
      hf hy w).1,innerSL_apply_apply]
  exact he.closure ((Inversion.q_smooth d.data σ).continuous.comp
    (continuous_id.prodMk continuous_const)) continuous_const hm

include d in
theorem c_exterior {x : X} (hx : R₀ ≤ ‖x‖) : c g u σ (x,w) = 1 := by
  rw [c,Inversion.square,G,d.data.flat x hx,inv_one,d.q_exterior σ w hx,form_one,
    real_inner_self_eq_norm_sq,norm_eq_of_mem_sphere,one_pow,Real.sqrt_one]

def state (z : X × Sphere) := State.pack z.2.val
  (Einstein.symmetric (g z.1) (isHermitian_iff_isSymm.mp (d.data.background.positive z.1).isHermitian))
  (d.a σ z.2 z.1) (d.N σ z.2 z.1)

theorem c_profile : State.c (d.state σ (x,w)) = c g u σ (x,w) :=
  (d.c_eq σ w x).symm

theorem q_profile (j : Fin 3) : State.q j (d.state σ (x,w)) = q u σ (x,w) j :=
  (d.q_eq σ w x j).symm

theorem r_expansion (j : Fin 3) :
    State.c (d.state σ (x,w)) - 1 = c g u σ (x,w) - 1 ∧
    State.r j (d.state σ (x,w)) = r u σ (x,w) j := by
  rw [State.r,d.c_profile,d.q_profile]
  exact ⟨rfl,rfl⟩

theorem state_exterior {x : X} (hx : R₀ ≤ ‖x‖) : d.state σ (x,w) = State.flat w := by
  have ha : d.a σ w x = 1 := by
    rw [← _root_.inv_inj,← d.c_eq,d.c_exterior σ w hx,inv_one]
  have hn : d.N σ w x = w.val := by
    rw [d.N_eq,d.c_exterior σ w hx,d.grad_eq,G,d.data.flat x hx,
      inv_one,inv_one,euclideanOperator_one,d.q_exterior σ w hx,one_smul]
  have hg : Einstein.symmetric (g x)
      (isHermitian_iff_isSymm.mp (d.data.background.positive x).isHermitian) =
      Einstein.symmetric 1 Matrix.isSymm_one := Subtype.ext (d.data.flat x hx)
  change State.pack w.val _ (d.a σ w x) (d.N σ w x) = _
  rw [ha,hn,hg]
  rfl

end Prepared
end Curvature.Initial.Bounds
