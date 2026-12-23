import Curvature.Optical.CapProducts.WeightedSources.Lengths
import Curvature.TransportCap.Remainders

/-!
# The bounds of the transport data for a ray input

For Lemma `st:fd136-5:weighted-sources`. With the comparison constant
`K = max(4,Λ_g,C₀,H,2H_ray)`, which is fixed by the ray choices, the cap data over a ray input are
cap data over the transport slab. The bounds of the ray input give the first order bounds with
`ε = η` and the scalar test with the constant `C_exc`. The cutoff ι has a Euclidean slope which
depends only on `C_K` and `Λ_g`.
-/

open Filter MeasureTheory Module Set Manifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section
set_option maxHeartbeats 480000
set_option synthInstance.maxSize 3072
set_option maxSynthPendingDepth 3

namespace Curvature.Optical.CapProducts

open Angular (Space Sphere)
open AngularGeometry AngularGeometry.NormalSlab
open Buffer Buffer.BufferSlab
open TransportCap (Cap Localizer Transport)

/-- The comparison constant of the transport data. -/
def comparison (q : RayChoices) : ℝ := max 4 (max q.Λ (max q.C₀ (max q.H (2*q.Hray))))

theorem comparison_le (q : RayChoices) : 4 ≤ comparison q ∧ q.Λ ≤ comparison q ∧
    q.C₀ ≤ comparison q ∧ q.H ≤ comparison q ∧ 2*q.Hray ≤ comparison q :=
  ⟨le_max_left _ _,(le_max_left _ _).trans (le_max_right _ _),
    ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _),
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _),
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
      (le_max_right _ _)⟩

theorem comparison_pos (q : RayChoices) : 0 < comparison q :=
  four_pos.trans_le (comparison_le q).1

/-- The bound for the Euclidean slope of the cutoff. -/
def slopeBound (q : RayChoices) : ℝ := max 1 (q.CK * √q.Λ)

variable {q : RayChoices} {S η : ℝ}

/-- The transport slab of a ray input. -/
def raySlab (D : FixedInput q.toFixedChoices S η) : Transport S (comparison q) :=
  transport D (comparison_le q).1 (comparison_le q).2.1

/-- The cutoff ι as a localizer of the size `η ≤ 1/64`. -/
def rayLocalizer (D : FixedInput q.toFixedChoices S η) (hη : η ≤ 1/64) :
    Localizer (slopeBound q) where
  ε := η
  pos := D.η_mem.1
  le := hη
  one_le := le_max_left _ _
  χ₀ := q.ι
  smooth := D.cut.ι_smooth
  range := D.cut.ι_mem
  slope x := (cutoff_slope D x).trans (le_max_right _ _)

variable (D : FixedData q.toFixedChoices S η) (E : CapDatum D)

/-- The transport cap of the cap data. -/
def rayCap : Cap (raySlab D.toFixedInput) where
  ν := D.ν
  Λ := 2^D.j
  c := D.cs
  one_le := one_le_pow₀ one_le_two
  pos := D.cs_mem.1
  le_one := D.cs_le.1.trans (by norm_num)
  η := E.χ
  borel_η := E.borel
  mem_η := E.mem
  off_cap θ hθ := E.off θ fun h => hθ (by
    rw [Metric.mem_closedBall,Subtype.dist_eq,dist_eq_norm]
    refine (D.mem_cap.mp h).trans_eq ?_
    rw [D.δ_eq,neg_div,Real.rpow_neg (by positivity),← Real.sqrt_eq_rpow]
    exact (div_eq_mul_inv _ _).symm)
  h₀ := E.h
  borel_h := E.datum.borel
  square := E.datum.square
  annular ξ hξ := E.datum.off ξ fun h => hξ ⟨h.1,h.2⟩
  j := D.j
  dyadic := rfl
  chord p hp θ _ := (D.chord p.1 hp p.2 θ D.ν).trans
    (mul_le_mul_of_nonneg_right (comparison_le q).2.2.2.1 (norm_nonneg _))

theorem rayCap_δ : (rayCap D E).δ = D.δ := (rayCap D E).δ_eq.trans D.δ_eq.symm

theorem rayCap_mem {θ : Sphere} : θ ∈ (rayCap D E).cap ↔ θ ∈ D.cap := by
  rw [Cap.mem_cap,rayCap_δ,D.mem_cap]
  rfl

theorem rayCap_cap : (rayCap D E).cap = D.cap := Set.ext fun _ => rayCap_mem D E

section Own

variable {D E}

/-- A bound for the norms on the own faces bounds the own norm. -/
theorem own_faces {H : ℝ × Space → Sphere → ℝ} {N : ℝ≥0∞}
    (h : ∀ θ ∈ D.cap, D.toOpticalSlab.ownNorm 2 θ (fun p => ‖H p θ‖ₑ) ≤ N) :
    (rayCap D E).own 2 H ≤ N := by
  refine TransportCap.own_le (rayCap D E).cap_measurable fun θ hθ s => ?_
  have h1 : (raySlab D.toFixedInput).family.face s θ = PhaseSlab.face D.phase s θ :=
    TransportCap.face_phase D.phase (mem_univ θ) s
  rw [h1,← eLpNorm_enorm]
  exact (le_iSup (fun s => eLpNorm (fun p => ‖H p θ‖ₑ) 2 (PhaseSlab.face D.phase s θ)) s).trans
    (h θ ((rayCap_mem D E).mp hθ))

/-- The norm `Q` in the centre chart is bounded by `Q^area`. -/
theorem centre_area (H : ℝ × Space → ℝ) :
    (rayCap D E).Q H ≤ D.areaQ D.ν (fun p => ‖H p‖ₑ) :=
  (label_norms D.charts H (comparison_le q).1).2.1

end Own

/-- The first order bounds of the transport data with `ε = η`. -/
theorem ray_first (D : RayData q S η) (E : CapDatum D.toFixedData) :
    (rayCap D.toFixedData E).FirstOrder η := by
  obtain ⟨-,-,h3,-,h5⟩ := comparison_le q
  have hη := D.η_mem.1
  have hR : 0 < q.Hray := zero_lt_one.trans_le q.one_le_Hray
  have h6 : q.Hray*η ≤ comparison q*η := mul_le_mul_of_nonneg_right (by linarith) hη.le
  have h7 : 2*q.Hray*η ≤ comparison q*η := mul_le_mul_of_nonneg_right h5 hη.le
  have hd : D.δ ≤ q.cF := (δ_le D.toFixedData).trans D.cs_le.2.1
  have hδ : 0 < D.δ := δ_pos D.toFixedData
  refine ⟨fun p hp θ => D.b_near hp p.2 θ,?_,?_,fun p hp θ _ => ?_,?_,fun p hp θ => ?_,?_⟩
  · refine own_faces fun θ _ => ?_
    refine (ownNorm_mono D.toFixedData (g := fun p => ‖D.formLength p (D.chi θ p)‖ₑ)
      fun p hp => ?_).trans ((D.chi_own θ).trans (ENNReal.ofReal_le_ofReal h6))
    exact (congrArg enorm (chi_size D.toFixedInput hp.1 θ)).le
  · refine own_faces fun θ _ => (d_own D.toFixedInput θ).trans ?_
    refine (add_le_add (D.second_own θ) (D.lapse_own θ)).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  · exact (D.cut.tau_le p.1 hp p.2 θ).trans (mul_le_mul_of_nonneg_right h3 hη.le)
  · refine (add_le_add ((centre_area _).trans_eq ?_) (centre_area _)).trans
      (le_self_add.trans ((D.ray_le D.ν).trans (ENNReal.ofReal_le_ofReal h6)))
    exact rayMixed_congr (fun p hp => congrArg enorm (chi_size D.toFixedInput hp D.ν)) ⊤ 2
  · exact (D.db_small p.1 hp p.2 θ).trans h6
  · rw [rayCap_δ]
    have h8 {θ : Sphere} (hθ : θ ∈ D.cap) : ‖(θ : Space) - D.ν‖ ≤ D.δ := D.mem_cap.mp hθ
    have h9 : (rayCap D.toFixedData E).own 2 (fun p θ => D.dScalar θ p - D.dScalar D.ν p) ≤
        ENNReal.ofReal (q.Hray*η*D.δ) :=
      own_faces fun θ hθ => D.d_increment θ D.ν D.δ (h8 hθ) hd
    refine (add_le_add (own_faces (N := ENNReal.ofReal (q.Hray*η*D.δ)) fun θ hθ => ?_)
      h9).trans ?_
    · refine (ownNorm_mono D.toFixedData (g := fun p =>
        ‖D.formLength p (D.chi θ p - D.chi D.ν p)‖ₑ) fun p hp => ?_).trans
          (D.chi_increment θ D.ν D.δ (h8 hθ) hd)
      exact (congrArg enorm (chi_jump D.toFixedInput hp.1 θ D.ν)).le
    · rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      nlinarith [mul_le_mul_of_nonneg_right h7 hδ.le]

/-- The scalar test of the transport data with the constant `C_exc`. -/
theorem ray_test (D : RayData q S η) (E : CapDatum D.toFixedData) :
    (rayCap D.toFixedData E).Test η q.Cexc := fun θ hθ => by
  have h1 : θ ∈ D.cap := (rayCap_mem D.toFixedData E).mp hθ
  have h2 : ‖(θ : Space) - D.ν‖ ≤ D.δ := D.mem_cap.mp h1
  have hd : D.δ ≤ q.cF := (δ_le D.toFixedData).trans D.cs_le.2.1
  have hC : 0 ≤ q.Cexc := zero_le_one.trans q.one_le_Cexc
  rw [rayCap_δ]
  refine le_trans (eLpNorm_congr_ae ?_).le ((D.excess θ D.ν (h2.trans hd)).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) h2 2) (by positivity))))
  filter_upwards [bulk_mem D.toFixedData] with p hp
  have h3 : (rayCap D.toFixedData E).jump p θ = D.formLength p (D.chi θ p - D.chi D.ν p) :=
    chi_jump D.toFixedInput hp.1 θ D.ν
  rw [h3]
  rfl

end Curvature.Optical.CapProducts
