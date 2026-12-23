import Curvature.Optical.Bootstrap.Prefix

/-!
# Bounds of a transported graph with separate constants

For Definition `depth:common-cap`. The metric comparison of a branch of `st:fd112-2:prefix` has the
constant `Λ` and the fields (2) and (3) have the constant `K₀`. The geometry and the norms of a
branch do not depend on the comparison constant, so both constants can be increased. Together with
the three cap rows this gives the bounds of `st:fd112-2:prefix` at the larger constant.
-/

open Filter MeasureTheory Set Manifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Optical.Bootstrap.Branch

open Angular (Sphere Space)
open Angular.Frequency (Sign)
open Sharp (X)
open Sharp.Frame (SlabField spatialGradient)
open Heat.Plane (Comparable)

set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false

variable {Λ s : ℝ} {σ : Sign} {w₀ : Sphere}

/-- The fields of `st:fd112-2:prefix` on one level, with the constant `K` in (2) and (3), for a
branch whose metrics are compared with the constant `Λ`. The three cap inequalities are omitted. -/
structure GraphBounds (B : Branch Λ s σ w₀) (z K h η : ℝ) : Prop where
  oriented : B.Oriented z
  continuous : B.ContinuousLists z
  chi : (B.chart z).E₁ (B.chart z).χ ≤ ENNReal.ofReal (K*η)
  zeta : (B.chart z).E₁ (B.chart z).zeta ≤ ENNReal.ofReal (K*η)
  kappa : (B.chart z).E₁ (B.chart z).kappa ≤ ENNReal.ofReal (K*η)
  kappaBar : (B.chart z).E₁ (B.chart z).kappaBar ≤ ENNReal.ofReal (K*η)
  defect : (B.chart z).E₁ (scalarField (B.geometry z).defect) ≤ ENNReal.ofReal (K*η)
  kP : (B.chart z).E₁ (B.chart z).kP ≤ ENNReal.ofReal (K*η)
  strong_chi : Sharp.xt s 2 ⊤ ((B.chart z).length (B.chart z).χ) ≤ ENNReal.ofReal (K*η)
  strong_zeta : Sharp.xt s 2 ⊤ ((B.chart z).length (B.chart z).zeta) ≤ ENNReal.ofReal (K*η)
  flux : B.flux z ≤ ENNReal.ofReal (K*η)
  lapse : B.lapseSize z ≤ ENNReal.ofReal (K*η)
  rays : B.rays z ≤ ENNReal.ofReal h

/-- The same branch with a larger comparison constant. -/
def enlarge (B : Branch Λ s σ w₀) {K : ℝ} (h : Λ ≤ K) : Branch K s σ w₀ where
  time := B.time
  one := B.one.trans h
  d := B.d
  full := B.full
  o := B.o
  x := B.x
  smooth := B.smooth
  diffeo := B.diffeo
  phase := B.phase
  velocity := B.velocity
  axes := B.axes
  graph := B.graph
  metric t ht u v :=
    ⟨(mul_le_mul_of_nonneg_right (inv_anti₀ (zero_lt_one.trans_le B.one) h) (sq_nonneg _)).trans
      (B.metric t ht u v).1,
      (B.metric t ht u v).2.trans (mul_le_mul_of_nonneg_right h (sq_nonneg _))⟩
  straight t ht y w :=
    ⟨(mul_le_mul_of_nonneg_right (inv_anti₀ (zero_lt_one.trans_le B.one) h)
      (add_nonneg (sq_nonneg _) (sq_nonneg _))).trans (B.straight t ht y w).1,
      (B.straight t ht y w).2.trans
        (mul_le_mul_of_nonneg_right h (add_nonneg (sq_nonneg _) (sq_nonneg _)))⟩
  lapse := B.lapse

section Plane
variable {K K' : ℝ} (P : Comparable K) (R : Comparable K')

theorem plane_length (hg : P.g = R.g) (y : X) {r q : ℕ} (T : Tensor X r q) :
    Tensor.metricNorm (P.riemannian.flat y) T = Tensor.metricNorm (R.riemannian.flat y) T := by
  rcases P with ⟨_,g,_,_,_⟩
  rcases R with ⟨_,g',_,_,_⟩
  change g = g' at hg
  subst g'
  rfl

theorem plane_gradient (hg : P.g = R.g) {r q : ℕ} (F : X → Tensor X r q) (y : X) :
    spatialGradient P F y = spatialGradient R F y := by
  rcases P with ⟨_,g,_,_,_⟩
  rcases R with ⟨_,g',_,_,_⟩
  change g = g' at hg
  subst g'
  rfl

end Plane

section Enlarge
variable (B : Branch Λ s σ w₀) {K : ℝ} (h : Λ ≤ K) (z : ℝ) {r q : ℕ} (F : SlabField r q)

theorem enlarge_geometry : (B.enlarge h).geometry z = B.geometry z := rfl

theorem enlarge_plane (t : ℝ) : (((B.enlarge h).chart z).P t).g = ((B.chart z).P t).g := by
  by_cases ht : t ∈ Icc 0 s
  · rw [BroadFace.Chart.P_eq _ ht,BroadFace.Chart.P_eq _ ht]
    rfl
  · rw [BroadFace.Chart.P,BroadFace.Chart.P,dif_neg ht,dif_neg ht]
    rfl

theorem enlarge_length : ((B.enlarge h).chart z).length F = (B.chart z).length F :=
  funext fun q => plane_length _ _ (B.enlarge_plane h z q.1) q.2 (F q)

theorem enlarge_gradient : ((B.enlarge h).chart z).gradient F = (B.chart z).gradient F :=
  funext fun q => plane_gradient _ _ (B.enlarge_plane h z q.1) (fun y => F (q.1,y)) q.2

theorem enlarge_energy : ((B.enlarge h).chart z).E₁ F = (B.chart z).E₁ F := by
  rw [BroadFace.Chart.E₁,BroadFace.Chart.E₁,BroadFace.Chart.bulk,BroadFace.Chart.bulk,
    BroadFace.Chart.bulk,enlarge_gradient,enlarge_length,enlarge_length,enlarge_length]
  rfl

theorem enlarge_flux : (B.enlarge h).flux z = B.flux z := rfl

theorem enlarge_lapse : (B.enlarge h).lapseSize z = B.lapseSize z := rfl

theorem enlarge_rays : (B.enlarge h).rays z = B.rays z := by
  rw [rays,rays]
  dsimp only [BroadFace.Chart.Q]
  rw [enlarge_length,enlarge_length,enlarge_length,enlarge_length]
  rfl

theorem enlarge_paths (H : B.ContinuousLists z) : (B.enlarge h).ContinuousLists z :=
  ⟨H.alpha,H.beta,H.rho,H.sigma,H.betaBar⟩

end Enlarge

/-- With the three cap rows these are the bounds of `st:fd112-2:prefix` at a larger constant. -/
theorem GraphBounds.bounds {B : Branch Λ s σ w₀} {z K h η K' : ℝ} {p : Heat.Profiles}
    (H : B.GraphBounds z K h η) (hΛ : Λ ≤ K') (hK : K ≤ K') (hη : 0 ≤ η)
    (hc : CapFields.Bounds ((B.enlarge hΛ).P₀ z) (B.cap z) p η) :
    (B.enlarge hΛ).Bounds z p h η := by
  have hm : ENNReal.ofReal (K*η) ≤ ENNReal.ofReal (K'*η) :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hK hη)
  refine ⟨H.oriented,hc,B.enlarge_paths hΛ z H.continuous,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact (B.enlarge_energy hΛ z _).trans_le (H.chi.trans hm)
  · exact (B.enlarge_energy hΛ z _).trans_le (H.zeta.trans hm)
  · exact (B.enlarge_energy hΛ z _).trans_le (H.kappa.trans hm)
  · exact (B.enlarge_energy hΛ z _).trans_le (H.kappaBar.trans hm)
  · exact (B.enlarge_energy hΛ z _).trans_le (H.defect.trans hm)
  · exact (B.enlarge_energy hΛ z _).trans_le (H.kP.trans hm)
  · rw [enlarge_length]
    exact H.strong_chi.trans hm
  · rw [enlarge_length]
    exact H.strong_zeta.trans hm
  · exact (B.enlarge_flux hΛ z).trans_le (H.flux.trans hm)
  · exact (B.enlarge_lapse hΛ z).trans_le (H.lapse.trans hm)
  · exact (B.enlarge_rays hΛ z).trans_le H.rays

end Curvature.Optical.Bootstrap.Branch
