import Curvature.Exterior.Column.Maps
import Curvature.Exterior.ModelData

/-!
# Gluing the comparison maps over their spatial columns

Step 3 of `st:fd094-1:comparison`. The chosen value comes from the
column centred at the spatial coordinate of the point. In a relative
neighbourhood of any point this selection agrees with one fixed
smooth representative. The two domains agree locally there, including
at the time faces, so their full differentials agree as well.
-/

open Filter Metric Set
open scoped ContDiff Topology Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.Exterior.Column

open Einstein (X SpatialVector point spacePart metric eta)
open Einstein.BottomConstraints (domain mem_domain)
open Sobolev (axis)

variable {f : Fields} {τ ρ : ℝ} {G : X → Chart.Form X} {U V : Set SpatialVector}

theorem domain_germ {z : X} (hu : IsOpen U) (hv : IsOpen V)
    (hx : spacePart z ∈ U) (hy : spacePart z ∈ V) :
    domain f.S U =ᶠ[𝓝 z] domain f.S V := by
  have hc : Continuous spacePart := Einstein.CanonicalData.spatialOut.continuous
  filter_upwards [hc.continuousAt (hu.mem_nhds hx),hc.continuousAt (hv.mem_nhds hy)]
    with w hw hw'
  exact propext (and_congr_right fun _ => iff_of_true hw hw')

theorem glue (hu : IsOpen U) (hρ : 0 < ρ) (hs : 0 < f.S)
    (F : SpatialVector → X → X)
    (hF : ∀ p ∈ U, Piece f (ball p ρ) G τ (F p))
    (he : ∀ p ∈ U, ∀ q ∈ U, EqOn (F p) (F q) (domain f.S (ball p ρ ∩ ball q ρ))) :
    ∃ Z : X → X, Piece f U G τ Z := by
  let Z := fun z => F (spacePart z) z
  have hm {z : X} (hz : z ∈ domain f.S U) :
      z ∈ domain f.S (ball (spacePart z) ρ) := ⟨hz.1,mem_ball_self hρ⟩
  have hz' {p : SpatialVector} (hp : p ∈ U) {z : X}
      (hz : z ∈ domain f.S U) (hy : spacePart z ∈ ball p ρ) : Z z = F p z :=
    he _ hz.2 p hp ⟨hz.1,mem_ball_self hρ,hy⟩
  have hc : Continuous spacePart := Einstein.CanonicalData.spatialOut.continuous
  have hd {z : X} (hz : z ∈ domain f.S U) :
      fderivWithin ℝ Z (domain f.S U) z =
      fderivWithin ℝ (F (spacePart z)) (domain f.S (ball (spacePart z) ρ)) z := by
    have hh : Z =ᶠ[𝓝[domain f.S U] z] F (spacePart z) := by
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
        (hc.continuousAt (ball_mem_nhds _ hρ))] with w hw hy
      exact hz' hz.2 hw hy
    rw [hh.fderivWithin_eq_of_mem hz]
    exact fderivWithin_congr_set (domain_germ (f := f) hu isOpen_ball hz.2 (mem_ball_self hρ))
  have hv {z : X} (hz : z ∈ domain f.S U) :
      push f U Z z = push f (ball (spacePart z) ρ) (F (spacePart z)) z := by
    rw [push,push,hd hz]
  refine ⟨Z,⟨⟨?_,?_⟩,fun _ hz => (hF _ hz.2).into (hm hz),?_,?_,?_,?_⟩⟩
  · intro z hz
    obtain ⟨L,O,ho,ho',hl,heq⟩ := (hF _ hz.2).extendsAt z (hm hz)
    have hm' : z ∈ spacePart ⁻¹' ball (spacePart z) ρ := by
      rw [mem_preimage]
      exact mem_ball_self hρ
    refine ⟨L,O ∩ spacePart ⁻¹' ball (spacePart z) ρ,ho.inter (isOpen_ball.preimage hc),
      ⟨ho',hm'⟩,hl.mono inter_subset_left,?_⟩
    rintro w ⟨hw,hw',hy⟩
    exact (heq ⟨⟨hw.1,hy⟩,hw'⟩).trans (hz' hz.2 hw hy).symm
  · intro z hz v w
    rw [hd hz]
    exact (hF _ hz.2).metric z (hm hz) v w
  · intro x hx
    simp only [Z,Einstein.spacePart_point]
    exact (hF x hx).bottom _ (mem_ball_self hρ)
  · intro x hx
    rw [hv (mem_domain.mpr ⟨left_mem_Icc.mpr hs.le,hx⟩),Einstein.spacePart_point]
    exact (hF x hx).initial _ (mem_ball_self hρ)
  · intro z hz
    rw [hv hz]
    exact (hF _ hz.2).bounded z (hm hz)
  · exact fun z hz => (hF _ hz.2).motion z (hm hz)

theorem comparison {p : Parameters} {η : ℝ} {j : ℕ} {c : SpatialVector}
    {C : ℕ → ℝ} {O : Set X} {g : X → Einstein.Sym 4} {Z : X → X}
    (d : Input p η f) (hj : radius p.jIn ≤ radius j) (hc : c ∈ buffer (radius j) 0)
    (ht : 0 < τ) (hC : ∀ q, 0 < C q)
    (dev : Einstein.FixedCylinder.Development τ (f.amplitude j) C
      ((f.scaled (radius j) c).spatial 0) ((f.scaled (radius j) c).k 0) O g)
    (h : Piece (f.scaled (radius j) c) (ball 0 (1/2)) (metric g) τ Z) :
    Nonempty (Comparison p η f j c τ 2 (fun q => ((q:ℝ)+1)^4 * C q)) := by
  refine ⟨⟨d,hj,hc,ht,by norm_num,fun q => mul_pos (by positivity) (hC _),
    O,dev.opened,ModelData.target_subset dev,g,dev.smooth,dev.signature,
    modelNorm_development dev,Z,⟨h.into,h.extendsAt⟩,h.bottom,?_,h.initial,h.bounded,h.motion⟩⟩
  exact fun z hz v w => (h.metric z hz v w).symm

end Curvature.Exterior.Column
