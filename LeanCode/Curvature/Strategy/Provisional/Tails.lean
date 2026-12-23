import Curvature.Strategy.Provisional.Tails.Decay
import Curvature.Strategy.Provisional.Tails.Paths

/-!
# Qualitative control in the transported cap labels

Lemma `st:a28-optical-prefix:tails`. For small cap inputs the graph and angular cap maps of an
exterior datum are transported by the flow of `nV` to global charts of all slices. The exterior
sequence gives one square integrable majorant in space and on all label planes. It bounds the maxima
of the measured fields on the rays, the first jets on the slices of the faces and `b⁻¹|τ|`, and it
gives the curvature paths. The scalars `τ` and `b - 1` tend to zero at spatial infinity.
-/

open Filter MeasureTheory Set Manifold
open scoped ENNReal Topology Manifold
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Strategy.Provisional

open Angular (Space Sphere)
open Dispersive.Rays (TransportedDatum)
open Initial.Annulus (CutoffInput Parameters)
open Optical (SliceDiffeo)
open Optical.NormalData (Event Sign Ψ)
open Optical.NormalizedPhase (AngularBasis label)
open Optical.PhaseSlab (tau)

variable {S Λ : ℝ} {T : TransportedDatum S}

/-- The conclusions which do not involve charts, with one constant for all times, signs, angles and
levels. The list of the first jets is `(χ,ζ,∇_Pχ,∇_Pζ,∇_L^Pχ,∇_L^Pζ)` and the coefficients are
`d,κ̄,τ,ν`. All lengths use the induced metric in each screen slot. -/
structure TailBounds (T : TransportedDatum S) (K : ℝ) : Prop where
  slices : ∀ (σ : Sign) (θ : Sphere) (c : ℝ), ∀ t ∈ Icc 0 S, ∀ f ∈ T.jets σ,
    eLpNorm (fun x => (T.phase σ).size (t,x) θ (f.2 (t,x) θ)) 2 (faceArea T σ θ c t) ≤
      ENNReal.ofReal K
  pointwise : ∀ (σ : Sign) (θ : Sphere), ∀ t ∈ Icc 0 S, ∀ x : Space,
    (∀ f ∈ T.jets σ ++ T.coefficients σ, (T.phase σ).size (t,x) θ (f.2 (t,x) θ) ≤ K) ∧
      |T.b σ (t,x) θ - 1| ≤ K
  decay : ∀ ε > 0, ∃ R : ℝ, ∀ (σ : Sign) (θ : Sphere), ∀ t ∈ Icc 0 S, ∀ x : Space, R ≤ ‖x‖ →
    |tau (T.phase σ) (t,x) θ| ≤ ε ∧ |T.b σ (t,x) θ - 1| ≤ ε
  majorant : ∃ G : Space → ℝ, Measurable G ∧ (∀ x, 0 ≤ G x) ∧ MemLp G 2 volume ∧
    ∀ (σ : Sign) (θ : Sphere), ∀ t ∈ Icc 0 S, ∀ x : Space,
      (T.b σ (t,x) θ)⁻¹ * |tau (T.phase σ) (t,x) θ| ≤ G x

/-- The conclusions in the transported charts. At time zero the inverse charts are the cap maps
`(v_σ,pr_{ω^⊥})` and `(v_σ,d_ωv_σ)` in the bases of the labels, at later times the charts are
composed with the flow of `nV`. The first label is `v_σ` and the angular labels are `(v_σ,d_ωv_σ)`.
The norms of `(χ,ζ,d_Pτ,μ,Bb)` in `L²_yL^∞_t` have one bound for all signs, angles, levels and both
charts, and the curvature components in the coordinate vectors of the graph chart are continuous
paths in `L²(dy)`. -/
structure TailCharts {h : UniformDatum T Λ} (L : LabelCharts h) (o : T.slab.Oriented) (K : ℝ) :
    Prop where
  caps : ∀ (σ : Sign) (θ : Sphere) (x : Space),
    (L.graph σ θ 0).symm x = graphLabels T σ (L.plane σ θ) x ∧
      (L.angular σ θ 0).symm x = angularLabels T σ (L.round σ θ) (0,x)
  transported : ∀ (σ : Sign) (θ : Sphere), ∀ t ∈ Icc 0 S, ∀ q : FaceLabels,
    L.graph σ θ t q = h.flow σ θ (t,L.graph σ θ 0 q) ∧
      L.angular σ θ t q = h.flow σ θ (t,L.angular σ θ 0 q)
  labels : ∀ (σ : Sign) (θ : Sphere), ∀ t ∈ Icc 0 S, ∀ x : Space,
    ((L.graph σ θ t).symm x).1 = T.v σ (t,x) θ ∧ ((L.angular σ θ t).symm x).1 = T.v σ (t,x) θ ∧
      label (L.round σ θ) ((L.angular σ θ t).symm x) =
        Ψ (fun q => T.v σ (q.1,q.2.1) q.2.2) t θ x
  differentials : L.Differentials (Icc 0 S) K
  smooth : ∀ (σ : Sign) (θ : Sphere),
    SliceDiffeo (Icc 0 S) (fun p : Event => (L.graph σ θ p.1).symm p.2)
        (fun p : ℝ × FaceLabels => L.graph σ θ p.1 p.2) ∧
      SliceDiffeo (Icc 0 S) (fun p : Event => (L.angular σ θ p.1).symm p.2)
        (fun p : ℝ × FaceLabels => L.angular σ θ p.1 p.2)
  maxima : ∀ (σ : Sign) (θ : Sphere) (c : ℝ),
    (L.graphChart σ θ).fiveMaxima c S ≤ ENNReal.ofReal K ∧
      (L.angularChart σ θ).fiveMaxima c S ≤ ENNReal.ofReal K
  paths : ∀ (σ : Sign) (θ : Sphere) (c : ℝ), (L.graphChart σ θ).CurvaturePaths o c

open Tails

section Bounds
variable {o : T.slab.Oriented} {σ : Sign} {θ : Sphere} {K D : ℝ} {N : ℕ} {u : ℕ → ℝ}
    (hK : 0 ≤ K) (hp : ∀ r, 0 ≤ profile N u r) (hu : Summable fun j : ℕ => 2^(3*j) * u j^2)
include hK hp hu

/-- The five maxima in one chart. -/
theorem fiveMaxima_le (C : FaceChart T σ θ) (hB : ∀ t ∈ Icc 0 S, ∀ q : FaceLabels,
      LengthsLe o σ θ (t,C.X (t,q)) (K * profile N u ‖Optical.NormalizedPhase.join q‖)) (c : ℝ) :
    C.fiveMaxima c S ≤ ENNReal.ofReal (5 * (K * √(massBound N u))) := by
  have hf {f : Σ r : ℕ, Event → Sphere → (ℝ × Space) [×r]→L[ℝ] ℝ} (hf : f ∈ T.measured σ) :
      C.maxNorm c S (fieldLength T σ θ fun p => f.2 p θ) ≤
        ENNReal.ofReal (K * √(massBound N u)) :=
    maxNorm_le C hK hp hu (F := fun p => f.2 p θ)
      (fun t ht q => hB t ht q f ((sub_fields o σ).2.1 hf)) c
  have h₀ : 0 ≤ K * √(massBound N u) := by positivity
  have h₁ := hf (f := ⟨2,T.chi σ⟩) (.head _)
  have h₂ := hf (f := ⟨1,T.zeta σ⟩) (.tail _ (.head _))
  have h₃ := hf (f := ⟨1,fun p θ => dTauField T σ θ p⟩) (.tail _ (.tail _ (.head _)))
  have h₄ := hf (f := ⟨0,fun p θ => massField T σ θ p⟩) (.tail _ (.tail _ (.tail _ (.head _))))
  have h₅ := hf (f := ⟨0,fun p θ => incomingField T σ θ p⟩)
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
  refine (add_le_add (add_le_add (add_le_add (add_le_add h₁ h₂) h₃) h₄) h₅).trans_eq ?_
  rw [← ENNReal.ofReal_add h₀ h₀,← ENNReal.ofReal_add (by positivity) h₀,
    ← ENNReal.ofReal_add (by positivity) h₀,← ENNReal.ofReal_add (by positivity) h₀]
  congr 1
  ring

end Bounds

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}

/-- **Lemma** `st:a28-optical-prefix:tails`. For a cap preparation and an upper size limit `ε` there
is `0 < ε₁ ≤ ε` such that every exterior datum over a cap input of size at most `ε₁`, including
zero, has the bounds above with a constant which depends on the datum. For any orthonormal bases of
the planes `ω^⊥` and of the round tangent planes there are transported graph and angular charts in
these coordinates with the same constant. -/
theorem tails (P : Preparation p) {ε : ℝ} (hε : 0 < ε) : ∃ ε₁ ∈ Ioc 0 ε,
    ∀ (Q : CutoffInput p) (hs : Q.d.η.toReal ≤ P.threshold), Q.d.η.toReal ≤ ε₁ →
      ∀ {S Λ : ℝ} {T : TransportedDatum S} (E : ExteriorData P Q hs Λ T) (o : T.slab.Oriented),
        ∃ K : ℝ, 1 ≤ K ∧ TailBounds T K ∧
          ∀ plane round : ∀ (_ : Sign) (θ : Sphere), AngularBasis θ,
            ∃ L : LabelCharts E.uniformDatum, L.plane = plane ∧ L.round = round ∧
              TailCharts L o K := by
  obtain ⟨ε₁,C₀,hε₁,hC₀,hcap⟩ := exists_cap_labels P hε
  refine ⟨ε₁,hε₁,fun Q hs hQ S Λ T E o => ?_⟩
  obtain ⟨J₁,-,hflow⟩ := straightened_flow E.one_le E.J E.summable E.tendsto
  obtain ⟨M,hM⟩ := ScreenJets.exists_velocity_ball T 0 (2^J₁)
  obtain ⟨K₂,D,-,hD,hflow⟩ := hflow M C₀ hC₀
  obtain ⟨-,hflow⟩ := hflow E rfl rfl rfl hM
  -- the charts in given bases
  have hcharts (plane round : ∀ (_ : Sign) (θ : Sphere), AngularBasis θ) :
      ∃ L : LabelCharts E.uniformDatum, L.plane = plane ∧ L.round = round ∧
        L.Differentials (Icc 0 S) D := by
    obtain ⟨g,f,hg,hf,h₁,h₂⟩ := hcap Q hs hQ E.initial plane round
    obtain ⟨L,hp,hr,-,hd,-⟩ := hflow plane round g f hg hf h₁ h₂
    exact ⟨L,hp,hr,hd⟩
  obtain ⟨N,K,hK,hu,hx,hq⟩ := exists_domination E o D
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  have hs₃ := summable_three E.summable
  have ht₃ := tendsto_of_summable hs₃
  have hp := profile_nonneg (N := N) (u := three E.a) hu
  obtain ⟨B,hB,hB'⟩ := profile_bounded (N := N) ht₃
  let m := massBound N (three E.a)
  have hm : 0 ≤ m := massBound_nonneg
  have hΛ : 0 ≤ Λ := zero_le_one.trans E.one_le
  let K₁ := D + (5 * (K * √m) + (K * √(Λ*D^2 * m) + (K*B + (1 + K))))
  have hD₀ : 0 ≤ D := zero_le_one.trans hD
  have hB₀ : 0 ≤ B := zero_le_one.trans hB
  have k₁ : 0 ≤ 5 * (K * √m) := by positivity
  have k₂ : 0 ≤ K * √(Λ*D^2 * m) := by positivity
  have k₃ : 0 ≤ K*B := by positivity
  have htau (σ : Sign) (θ : Sphere) {t : ℝ} (ht : t ∈ Icc 0 S) (x : Space) :
      |tau (T.phase σ) (t,x) θ| ≤ K * profile N (three E.a) ‖x‖ := by
    rw [← size_scalar (T := T) (σ := σ) (p := (t,x)) (θ := θ)]
    exact (hx σ θ t ht x).2 ⟨0,fun p θ => Dispersive.Rays.scalar _ (tau (T.phase σ) p θ)⟩
      ((sub_fields o σ).2.2.2 (.tail _ (.tail _ (.head _))))
  refine ⟨K₁,by simp only [K₁]; linarith,⟨fun σ θ c t ht f hf => ?_,
    fun σ θ t ht x => ⟨fun f hf => ?_,?_⟩,fun ε hε => ?_,?_⟩,fun plane round => ?_⟩
  · obtain ⟨L,-,-,hd⟩ := hcharts (fun _ θ => Initial.CapArea.frame θ)
      fun _ θ => Initial.CapArea.frame θ
    have H := (controlled L E.initial hd σ θ).1
    refine (slice_norm_le (L.graphChart σ θ) hK₀ hp hs₃ (F := fun p => f.2 p θ)
      (fun t ht q => hq σ θ _ H t ht q f ((sub_fields o σ).2.2.1 hf)) H E.uniformDatum hD c
        ht).trans (ENNReal.ofReal_le_ofReal ?_)
    simp only [K₁]
    linarith
  · have h := (hx σ θ t ht x).2 f ((List.mem_append.mp hf).elim
      (fun h => (sub_fields o σ).2.2.1 h) fun h => (sub_fields o σ).2.2.2 h)
    refine (h.trans (mul_le_mul_of_nonneg_left (hB' _) hK₀)).trans ?_
    simp only [K₁]
    linarith
  · have h := (hx σ θ t ht x).1
    have h₁ := abs_sub (T.b σ (t,x) θ) 1
    rw [abs_one] at h₁
    simp only [K₁]
    linarith [abs_nonneg (T.b σ (t,x) θ)⁻¹]
  · obtain ⟨R₁,h₁⟩ := profile_small (N := N) ht₃ (div_pos hε (zero_lt_one.trans_le hK))
    obtain ⟨R₂,h₂⟩ := lapse_decay E hε
    refine ⟨max R₁ R₂,fun σ θ t ht x hR => ⟨(htau σ θ ht x).trans ?_,
      h₂ σ θ t ht x ((le_max_right _ _).trans hR)⟩⟩
    refine (mul_le_mul_of_nonneg_left (h₁ _ ((le_max_left _ _).trans hR)) hK₀).trans_eq ?_
    exact mul_div_cancel₀ _ (zero_lt_one.trans_le hK).ne'
  · have hG : Measurable fun x : Space => K*K * profile N (three E.a) ‖x‖ :=
      (profile_measurable.comp measurable_norm).const_mul _
    refine ⟨fun x => K*K * profile N (three E.a) ‖x‖,hG,
      fun x => mul_nonneg (by positivity) (hp _),⟨hG.aestronglyMeasurable,?_⟩,
      fun σ θ t ht x => ?_⟩
    · refine (eLpNorm_le_profile (ρ := fun x : Space => ‖x‖) (mul_nonneg hK₀ hK₀) hm hp
        (.of_forall fun x => ?_) (lintegral_space hs₃)).trans_lt ENNReal.ofReal_lt_top
      exact (Real.enorm_eq_ofReal (mul_nonneg (by positivity) (hp _))).le
    · have h := (hx σ θ t ht x).1
      have h₁ : (T.b σ (t,x) θ)⁻¹ ≤ K :=
        (le_abs_self _).trans (by linarith [abs_nonneg (T.b σ (t,x) θ)])
      exact (mul_le_mul h₁ (htau σ θ ht x) (abs_nonneg _) hK₀).trans_eq (mul_assoc _ _ _).symm
  · obtain ⟨L,hL₁,hL₂,hd⟩ := hcharts plane round
    have H (σ θ) := controlled L E.initial hd σ θ
    have hle : D ≤ K₁ := by simp only [K₁]; linarith
    have hmax : 5 * (K * √m) ≤ K₁ := by simp only [K₁]; linarith
    refine ⟨L,hL₁,hL₂,fun σ θ x => ⟨?_,L.angular_symm σ θ 0 (zero_time T) x⟩,fun σ θ t ht q =>
      ⟨(L.transported σ θ ht).1 q,(L.transported σ θ ht).2.2.1 q⟩,
      fun σ θ t ht x => L.labels σ θ ht x,?_,
      fun σ θ => ⟨(L.graphChart σ θ).slices,(L.angularChart σ θ).slices⟩,fun σ θ c => ⟨?_,?_⟩,
      fun σ θ c => curvature_paths (H σ θ).1 E.uniformDatum o hD hK₀ hp hs₃
        (hq σ θ _ (H σ θ).1) c⟩
    · rw [L.graph_symm σ θ 0 (zero_time T),UniformDatum.back_zero]
    · exact ⟨fun σ θ t ht q w => (hd.graph σ θ t ht q w).trans
          (mul_le_mul_of_nonneg_right hle (norm_nonneg _)),
        fun σ θ t ht x v => (hd.graph_symm σ θ t ht x v).trans
          (mul_le_mul_of_nonneg_right hle (norm_nonneg _)),
        fun σ θ t ht q w => (hd.angular σ θ t ht q w).trans
          (mul_le_mul_of_nonneg_right hle (norm_nonneg _)),
        fun σ θ t ht x v => (hd.angular_symm σ θ t ht x v).trans
          (mul_le_mul_of_nonneg_right hle (norm_nonneg _))⟩
    · exact (fiveMaxima_le hK₀ hp hs₃ _ (hq σ θ _ (H σ θ).1) c).trans
        (ENNReal.ofReal_le_ofReal hmax)
    · exact (fiveMaxima_le hK₀ hp hs₃ _ (hq σ θ _ (H σ θ).2) c).trans
        (ENNReal.ofReal_le_ofReal hmax)

end Curvature.Strategy.Provisional
