import Curvature.Registration.Setting
import Curvature.Geometry.NormalLapse.Curve

/-!
# The normal acceleration and its spatial character

For `st:fe001-1:graphs`, the ambient acceleration is the covariant
derivative in the direction of the unit normal. Its multiple by the
positive lapse is the pushforward of the spatial lapse gradient.
This shows orthogonality also on the two caps.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Registration.SmallGraph

open Harmonic (X)
open Temporal (Leaf)
open Scalar (Target)
open Identification (chart_deriv chart_value)
open NormalLapse.Product (normalCurve normalRate)

local notation "S" => 𝓘(ℝ,X)
local notation "D₄" => 𝓘(ℝ,Target)
variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace X N]
    {I : ModelWithCorners ℝ E H} {g : BilinearField I M} {J : Time.Domain}
    {t : M → ℝ} {F : ℝ × N → M}
    [FiniteDimensional ℝ E] [IsManifold I ∞ M] [IsManifold S ∞ N]
    [T2Space M] [SecondCountableTopology M] [T2Space N] [SecondCountableTopology N]
    [ConnectedSpace N] {T : ℝ} {γ : BilinearField S N}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold S ∞ (Leaf J t s)]
    (h : Physical I g J t F 0 T γ) (hs : h.Smooth)
    {Y : M → Target} {G : Target → Chart.Form Target} {V U₁ : Set Target}
    {ν : Target → Target} {W : Set M} {x : N} {U : Set ℝ} {r : ℝ}

def acceleration (p : M) : TangentSpace I p :=
  h.space.slab.metric.toSmoothMetric.vectorDerivative (normal I g t) p (normal I g t p)

include hs

theorem acceleration_orthogonal (p : M) :
    g p (normal I g t p) (acceleration h p) = 0 := by
  obtain ⟨⟨s,x⟩,hp⟩ := h.param.onto p
  change F (s.val,x) = p at hp
  subst p
  let e := NormalLapse.leaf F s.val
  have he : t ∘ e = fun _ => s.val := funext (h.param.level _ s.property)
  have hc := mfderiv_comp x (hs.1.clock_smooth.mdifferentiable (by simp) (e x))
    ((hs.1.leaf_smooth s.property).mdifferentiable (by simp) x)
  rw [he,mfderiv_const] at hc
  have hz (v : TangentSpace S x) :
      g (e x) (normal I g t (e x)) (mfderiv S I e x v) = 0 :=
    h.space.slab.metric.toSmoothMetric.normal_orthogonal (DFunLike.congr_fun hc.symm v)
  have hacc := hs.1.acceleration s.property x
  rw [normalVelocity,map_smul] at hacc
  apply mul_left_cancel₀ (h.space.slab.lapse_pos (F (s.val,x))).ne'
  rw [mul_zero,← smul_eq_mul,← map_smul]
  unfold acceleration
  rw [hacc]
  exact hz _

theorem acceleration_nonnegative (p : M) : 0 ≤ g p (acceleration h p) (acceleration h p) := by
  by_cases ha : acceleration h p = 0
  · simp [ha]
  have hzero : mvfderiv I t p (acceleration h p) = 0 := by
    rw [h.clock_normal,acceleration_orthogonal h hs,neg_zero,zero_div]
  exact (h.space.slab.spatial_positive hzero ha).le

theorem acceleration_transport {p : M} (hp : R1At I g t Y G ν U₁ p) :
    let Z := pushedNormal I g t Y p
    let W := mvfderiv I Y p (acceleration h p)
    G (Y p) Z Z = -1 ∧ G (Y p) Z W = 0 ∧
      G (Y p) W W = g p (acceleration h p) (acceleration h p) :=
  ⟨(hp.metric _ _).symm.trans (h.space.slab.unit p),
    (hp.metric _ _).symm.trans (acceleration_orthogonal h hs p),(hp.metric _ _).symm⟩

theorem normal_coordinate_rate (hr : r ∈ J.carrier) {a : M} {K : E → Chart.Form E}
    {D : Set E} (hK : MetricRepresentative I g a (F (r,x)) K D) :
    let p := F (r,x)
    HasDerivWithinAt (normalCurve I g t F a x)
      (chartD I a p (lapse I g t p • acceleration h p) -
        Chart.christoffel K (extChartAt I a p)
          (chartD I a p (normalVelocity I g t p)) (normalCurve I g t F a x r)) J.carrier r := by
  intro p
  have hd := hs.1.normal_derivative hr hK
  rw [normalRate,← hs.1.acceleration hr x,normalVelocity,map_smul] at hd
  exact hd

end Curvature.Registration.SmallGraph
