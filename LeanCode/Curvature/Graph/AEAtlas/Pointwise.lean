import Curvature.Graph.AEAtlas.Entries
import Curvature.Restart.BallSupremum

/-!
# Pointwise bounds in the cores and on the entire end

Every exterior point, even arbitrarily near the inner boundary,
belongs to a unit ball contained in the exterior. These and the
radius-three cores use one embedding constant.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Matrix.Norms.Frobenius Real
noncomputable section

namespace Curvature.Graph.AEAtlas

open Harmonic (X metricMatrix)
open WaveAtlas (Layout higherSize array derivative)
open Sobolev (classicalGradient)
open Weighted (Region unweightedNorm)
open Weighted.Elliptic (CoreAtlas)
open Restart.BallSupremum (constant constant_nonneg pointwise)
local notation "S" => 𝓘(ℝ,X)
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold S ∞ Y] [ConnectedSpace Y] [T2Space Y] [SecondCountableTopology Y]

def embedding := max (constant 1) (constant 3)

theorem embedding_nonneg : 0 ≤ embedding :=
  (constant_nonneg zero_lt_one).trans (le_max_left _ _)

/-- The chart's actual target as an open subset. -/
def domain (A : CoreAtlas Y) (q : A.Index) : Region :=
  ⟨(A.chart q).target,(A.chart q).open_target⟩

theorem domain_end (A : CoreAtlas Y) (i : Fin A.ne) :
    domain A (.inl i) = Weighted.exterior A.R₀ := SetLike.ext' (A.end_target i)

theorem domain_core (A : CoreAtlas Y) (i : Fin A.nc) :
    domain A (.inr i) = Weighted.ball 3 :=
  SetLike.ext' ((A.core_target i).trans (WaveAtlas.ball_eq _).symm)

theorem ball_cover (A : CoreAtlas Y) (q : A.Index) {x : X} (hx : x ∈ (A.chart q).target) :
    ∃ (c : X) (r : ℝ), 0 < r ∧ constant r ≤ embedding ∧
      ball c r ⊆ domain A q ∧ x ∈ ball c r := by
  cases q with
  | inl i =>
    have hh := A.end_mem i |>.mp hx
    obtain ⟨p,hp⟩ := WaveAtlas.centered (show (0:ℝ) < 1/2 by norm_num) A.radius hh
    have hc : A.R₀ + 1 ≤ ‖p.val‖ := by simpa using p.property
    refine ⟨p.val,1,zero_lt_one,le_max_left _ _,?_,?_⟩
    · rw [domain_end]
      intro z hz
      rw [mem_ball,dist_eq_norm,norm_sub_rev] at hz
      change A.R₀ < ‖z‖
      linarith [norm_sub_norm_le p.val z]
    · rw [mem_ball,dist_eq_norm]
      simpa using mem_ball_zero_iff.mp hp
  | inr i =>
    have he : domain A (.inr i) = Weighted.ball 3 := domain_core A i
    refine ⟨0,3,by norm_num,le_max_right _ _,?_,(A.core_target i).le hx⟩
    rw [he,WaveAtlas.ball_eq]

theorem evaluate (A : CoreAtlas Y) (q : A.Index) {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {f : X → V} (hs : ContDiffOn ℝ ∞ f (domain A q)) {B : ℝ} (hb : 0 ≤ B)
    (hf : unweightedNorm (domain A q) 2 f ≤ ENNReal.ofReal B)
    {x : X} (hx : x ∈ (A.chart q).target) : ‖f x‖ ≤ embedding * B := by
  obtain ⟨c,r,hr,he,hB,hx'⟩ := ball_cover A q hx
  have hm : Weighted.MemSobolev (domain A q) 2 f :=
    ⟨Weighted.classical_localSobolev (hs.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)),hf.trans_lt ENNReal.ofReal_lt_top⟩
  have hv := ENNReal.toReal_mono ENNReal.ofReal_ne_top hf
  rw [ENNReal.toReal_ofReal hb] at hv
  exact (pointwise hr hm hs.continuousOn hB hx').trans
    (mul_le_mul he hv ENNReal.toReal_nonneg embedding_nonneg)

theorem pointwise_bounds (A : CoreAtlas Y) (q : A.Index)
    {g k : BilinearField S Y} (hg : IsRiemannian S g)
    (hk : Atlas.SmoothEntries Initial.basis k) {B₂ B₃ : ℝ} (hb₂ : 0 ≤ B₂) (hb₃ : 0 ≤ B₃)
    (h₂ : higherSize (domain A q) (A.chart q) g k 2 ≤ ENNReal.ofReal B₂)
    (h₃ : higherSize (domain A q) (A.chart q) g k 3 ≤ ENNReal.ofReal B₃)
    {x : X} (hx : x ∈ (A.chart q).target) :
    √(∑ i, ‖RicciCoordinates.part i (metricMatrix (A.chart q) g) x‖^2) ≤ embedding * B₂ ∧
    √(∑ i, ∑ j, ‖RicciCoordinates.hess (metricMatrix (A.chart q) g) x i j‖^2) ≤
      embedding * (2*B₃) ∧
    ‖array (A.chart q) k x‖ ≤ embedding * B₂ := by
  have hs : Atlas.SmoothEntries Initial.basis g :=
    fun _ h => (Atlas.smooth_entries_iff Initial.basis).mpr (hg.chart_metric h).smooth
  have hd : ContDiffOn ℝ ∞ (derivative (A.chart q) g) (domain A q) :=
    WaveAtlas.derivative_smooth (A.atlas q) hs
  have hh : ContDiffOn ℝ ∞ (classicalGradient (derivative (A.chart q) g)) (domain A q) :=
    (contDiffOn_piLp 2).mpr fun _ =>
      ((hd.fderiv_of_isOpen (domain A q).isOpen (by simp)).clm_apply contDiffOn_const)
  rw [first_length hg (A.atlas q) hx,second_length hg (A.atlas q) hx]
  refine ⟨evaluate A q hd hb₂ (le_self_add.trans h₂) hx,
    evaluate A q hh (by positivity) ?_ hx,
    evaluate A q (WaveAtlas.array_smooth (A.atlas q) hk) hb₂ (le_add_self.trans h₂) hx⟩
  rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),ENNReal.ofReal_ofNat]
  exact (WaveAtlas.Spatial.gradient hd 2).trans (mul_le_mul_right (le_self_add.trans h₃) _)

end Curvature.Graph.AEAtlas
