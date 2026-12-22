import Curvature.Optical.Bootstrap.Joint
import Curvature.Optical.Bootstrap.Sharp.Windows

/-!
# Sharp bounds on all positive faces at one threshold

For `st:a16-sharp:main` choose the scalar, resolvent and joint
constants before the prefix. The two applications use one graph
and one positive frame for both the original flux and the real pair.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Optical.Bootstrap.SharpEstimate

open Sharp (X Cutoff slab Q)
open Sharp.Frame (ListSpace)
open Resolvent (gradientWords gradientEnergy)
open Sobolev (Gradient L2Class Hs)
open Heat (Profiles)
open Heat.Parameter (Time)
open Massive.EnergyProduct (restrict)
open Angular (Sphere Space)
open Angular.Frequency (Sign)
open Joint (Grad)

variable {C : Cutoff} {p : Profiles} {K₀ h η s B L : ℝ} (A : SmallFace C p K₀ h η s)

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 600000

structure FaceBounds (B : ℝ) (Pχ Gχ : PlaneEvent → Grad 2) (Pζ Gζ : PlaneEvent → Grad 1) : Prop where
  size : K₀ * η ∈ Ioc 0 1
  flux : A.B.flux A.z ≤ ENNReal.ofReal (K₀*η)
  cap : ∀ x, A.setting.e 0 x = Root.frame (A.B.P₀ A.z) x
  pair : ∃ W D w₀ E w d e, GraphPair.Solution A B W D w₀ E w d e
  w : WindowControl (areaBlocks p A.comparison (A.setting.list A.w))
    (A.comparison.B0 p (restrict s (A.setting.list A.w)))
  mass : WindowControl (areaBlocks p A.comparison (A.setting.list (scalarField A.mass)))
    (A.comparison.B0 p (restrict s (A.setting.list (scalarField A.mass))))
  chi : Joint.Decomposition A (A.setting.list A.setting.χ) Pχ Gχ
  zeta : Joint.Decomposition A (A.setting.list A.setting.zeta) Pζ Gζ
  six : Degenerate.six A.toSelection A.comparison ≤ ENNReal.ofReal (B*η)
  chi_bound : Joint.sizeOnFace A Pχ Gχ ≤ ENNReal.ofReal (B*η)
  zeta_bound : Joint.sizeOnFace A Pζ Gζ ≤ ENNReal.ofReal (B*η)

private theorem collect {a b c d e k : ℝ≥0∞} (h : a + (d+e + (b+c)) ≤ k) :
    a + b + c + d + e ≤ k := by
  exact le_trans (le_of_eq (by ac_rfl)) h

theorem combine {W D w₀ E w d e Pχ Gχ Pζ Gζ}
    (hs : Scalar.Conclusion A B W D w₀ E w d e)
    (hy : Joint.Conclusion A L Pχ Gχ Pζ Gζ) (hb : 1 ≤ B) (hl : 1 ≤ L)
    {K : ℝ} (hk : B + L ≤ K) :
    FaceBounds A K Pχ Gχ Pζ Gζ := by
  have hn := A.positive.le
  have h₁ := (le_add_of_nonneg_right (zero_le_one.trans hl)).trans hk
  have h₂ := (le_add_of_nonneg_left (zero_le_one.trans hb)).trans hk
  have ht := hy.bound.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right h₂ hn))
  have hblocks : Joint.blocks A < ⊤ :=
    (le_trans le_self_add (le_trans le_self_add le_self_add)).trans_lt
      (hy.bound.trans_lt ENNReal.ofReal_lt_top)
  obtain ⟨hw,hm⟩ := ENNReal.add_lt_top.mp hblocks
  refine ⟨hs.small,A.bounds.flux,A.initial,⟨_,_,_,_,_,_,_,hs.graph.mono h₁⟩,
    w_windows A hy.w hw,mass_windows A hy.mass hm,hy.chi,hy.zeta,?_,
    le_trans le_add_self (le_trans le_self_add ht),le_add_self.trans ht⟩
  have hy' : Joint.blocks A + Joint.rays A ≤ ENNReal.ofReal (L*η) :=
    le_trans le_self_add (le_trans le_self_add hy.bound)
  have he := (Scalar.add_bound (zero_le_one.trans hb) (zero_le_one.trans hl) hn hs.rays hy').trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hk hn))
  change Q s (Scalar.defect A) + Q s (A.setting.list A.setting.kappaBar) +
    Q s (A.setting.list A.setting.χ) + Q s (A.setting.list A.setting.zeta) +
    A.comparison.B0 p (restrict s (A.setting.list A.w)) +
    A.comparison.B0 p (restrict s (A.setting.list (scalarField A.mass))) ≤ _
  rw [Scalar.defect_eq]
  unfold Joint.blocks Joint.rays at he
  exact collect he

def PositiveFaces (C : Cutoff) (p : Profiles) (K₀ δ K : ℝ) : Prop :=
  ∀ {h η s : ℝ} (A : SmallFace C p K₀ h η s), h ≤ δ → η ≤ δ →
    ∃ Pχ Gχ Pζ Gζ, FaceBounds A K Pχ Gχ Pζ Gζ

theorem positive_faces (C : Cutoff) (p : Profiles) (hk : 1 ≤ K₀) :
    ∃ δ K : ℝ, δ ∈ Ioc 0 1 ∧ δ + δ ≤ threshold K₀ ∧ K₀^((3:ℝ)/2) ≤ K ∧
      0 < K ∧ PositiveFaces C p K₀ δ K := by
  obtain ⟨cg,_,b,hg,_,_,_,_,G⟩ := GraphPair.graph_pair C hk
  obtain ⟨cR,R,hr,_,_,H⟩ := Resolvent.common C hk
  have hb := Scalar.cost_one K₀ b
  obtain ⟨cy,Y,hy,hY,J⟩ := Joint.mass H (zero_lt_one.trans_le hb) p
  let c := min (threshold K₀) (min (Scalar.radius K₀ cg) (min cR cy))
  let K := max (K₀^((3:ℝ)/2)) (Scalar.cost K₀ b + Y)
  obtain ⟨ht,hl⟩ := threshold_range hk
  have hpos : 0 < c := lt_min ht (lt_min (Scalar.radius_pos hk hg) (lt_min hr hy))
  have hle : c ≤ 1 := (min_le_left _ _).trans hl
  have htime : c/2 + c/2 = c := by ring
  refine ⟨c/2,K,⟨by positivity,by linarith⟩,htime.trans_le (min_le_left _ _),le_max_left _ _,
    lt_of_lt_of_le (by positivity) (le_max_right _ _),?_⟩
  intro h η s A hh hη
  have hsmall := (add_le_add hh hη).trans_eq htime
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp (le_min_iff.mp hsmall).2
  obtain ⟨W,D,w₀,E,w,d,e,hS⟩ := Scalar.scalar G A h₁
  obtain ⟨P,G₁,P',G₂,hJ⟩ := J A h₂ hS.weak hS.pair
  exact ⟨P,G₁,P',G₂,combine A hS hJ hb hY (le_max_right _ _)⟩

end Curvature.Optical.Bootstrap.SharpEstimate
