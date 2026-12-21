import Curvature.WaveAtlas.Transition.Vertical

/-!
# Propagation of the full first jet from one cap

For `st:a15-collar:transition` first obtain equality on the open
part of the cone, and differentiate there. At each strictly later
parameter, continuity of the first jet recovers the closed ball.
-/

open Filter Module Set Metric
open scoped Matrix.Norms.L2Operator ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.WaveAtlas.Transition

open Einstein
open Sobolev (axis Domain)
open Registration
open Registration.Gauge (cap cone Clock Field)
local notation "Ω" => Einstein.NormalFlow.slab


variable {O : Set X} {g h : Field} {b r D δ : ℝ} {H : Gauge.Map} {x : X}

def first (g : Field) (x : X) := (g x,jet g x)
def Agrees (g h : Field) (b r : ℝ) := EqOn (first g) (first h) (cap b r)

theorem NormalMetric.first_continuous (hg : NormalMetric O g) (ho : IsOpen O) :
    ContinuousOn (first g) O :=
  hg.smooth.continuousOn.prodMk (continuousOn_pi.mpr fun i => (jet_smooth ho hg.smooth i).continuousOn)

theorem agrees_iff : Agrees g h b r ↔
    EqOn (g ∘ point b) (h ∘ point b) (closedBall 0 r) ∧
    EqOn (jet g ∘ point b) (jet h ∘ point b) (closedBall 0 r) := by
  constructor
  · intro he
    exact ⟨fun y hy => congrArg Prod.fst (he (Gauge.cap_point.mpr hy)),
      fun y hy => congrArg Prod.snd (he (Gauge.cap_point.mpr hy))⟩
  rintro ⟨h₀,h₁⟩ x hx
  rw [Gauge.cap_image] at hx
  obtain ⟨y,hy,rfl⟩ := hx
  exact Prod.ext (h₀ hy) (h₁ hy)

theorem strict_nhds (hx : x ∈ cone b r D δ) (ht : x 0 < b) :
    ∀ᶠ z in 𝓝 x, z ∈ cone b r D δ ∧ z 0 < b := by
  have hc : Continuous (fun z : X => z 0) := (EuclideanSpace.proj (0 : Fin 4)).continuous
  have hs : Continuous spacePart := spacetime.symm.continuous.snd
  have ho : IsOpen {z : X | ‖spacePart z‖ < r-D*(b-z 0)} :=
    isOpen_lt hs.norm (continuous_const.sub (continuous_const.mul (continuous_const.sub hc)))
  filter_upwards [hc.continuousAt.eventually (Ioo_mem_nhds hx.1 ht),ho.eventually_mem hx.2.2]
    with y hy hy'
  exact ⟨⟨hy.1,hy.2.le,hy'⟩,hy.2⟩

theorem interior_jet (ho : IsOpen O) (hg : NormalMetric O g) (hh : NormalMetric O h)
    (hD : 0 < D) (K : Gauge.Comparison O b r g h D H δ)
    (hx : x ∈ cone b r D δ) (ht : x 0 < b) : first g x = first h x := by
  have he : g =ᶠ[𝓝 x] h := by
    filter_upwards [strict_nhds hx ht] with z hz
    have hid : (H : X → X) =ᶠ[𝓝 z] id :=
      (strict_nhds hz.1 hz.2).mono fun _ hy => fixes_cone ho hg hh hD K hy.1
    apply coefficient_eq
    intro u v
    rw [K.pullback z hz.1,hid.eq_of_nhds,hid.fderiv_eq,fderiv_id]
    rfl
  exact Prod.ext he.eq_of_nhds (funext fun i => DFunLike.congr_fun (he.fderiv_eq (𝕜 := ℝ)) (axis i))

theorem closed_jet (ho : IsOpen O) (hg : NormalMetric O g) (hh : NormalMetric O h)
    (hD : 0 < D) (K : Gauge.Comparison O b r g h D H δ)
    {t : ℝ} (ht : t ∈ Ioo (b-δ) b) (hr : 0 < r-D*(b-t)) (hs : cap t (r-D*(b-t)) ⊆ O) :
    Agrees g h t (r-D*(b-t)) := by
  let R := r-D*(b-t)
  have hc : Continuous (point t) := spacetime.continuous.comp (continuous_const.prodMk continuous_id)
  have hm : MapsTo (point t) (closedBall 0 R) O :=
    fun _ hy => hs (Gauge.cap_point.mpr hy)
  have he : EqOn (first g ∘ point t) (first h ∘ point t) (ball 0 R) := by
    intro y hy
    refine interior_jet ho hg hh hD K (x := point t y) ⟨ht.1,ht.2.le,?_⟩ ht.2
    rw [spacePart_point,point_time]
    exact mem_ball_zero_iff.mp hy
  have he' := he.of_subset_closure ((hg.first_continuous ho).comp hc.continuousOn hm)
    ((hh.first_continuous ho).comp hc.continuousOn hm) ball_subset_closedBall
      (closure_ball _ hr.ne').symm.subset
  intro x hx
  rw [Gauge.cap_image] at hx
  obtain ⟨y,hy,rfl⟩ := hx
  exact he' hy

end Curvature.WaveAtlas.Transition
