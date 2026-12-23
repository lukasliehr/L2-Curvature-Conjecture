import Curvature.Strategy.Provisional.CapBounds
import Curvature.Strategy.Provisional.CapTransfer
import Curvature.Strategy.Provisional.Inputs

/-!
# Cap bounds on the signed faces

Lemma `st:fd152-2:cap-traces`. The signed phases of a prefix are evolutions of the cap input at the
angle `-σω` of the seed, so Theorem `st:a16-optical-cap:traces` bounds the rows of every face by the
actual size of the cap. The operator norms of the angular derivatives are at most the square sums
over a round frame. The constant and the threshold are chosen before the input, the product and the
labels.
-/

open Filter MeasureTheory Metric Set Matrix Manifold
open scoped Curvature.Optical.Slab ENNReal ContDiff Topology Manifold RealInnerProductSpace
open scoped Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Strategy.Provisional

open Angular (Space Sphere planeAt)
open Dispersive (angularD)
open Dispersive.Rays (TransportedDatum)
open Heat (Profiles)
open Heat.Plane (Comparable)
open Initial
open Initial.Annulus (CutoffInput Parameters)
open Initial.CapArea (frame)
open Optical
open Optical.InitialCap (Arrays Section Expansion)
open Optical.NormalData (Sign plus minus signs)

set_option maxSynthPendingDepth 3

/-! ### Operator norms and square sums -/

section Frame
variable {V E κ : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Fintype κ] (b : OrthonormalBasis κ ℝ V)

/-- The operator norm is at most the square sum over an orthonormal frame. -/
theorem opNorm_frame (F : V →L[ℝ] E) : ‖F‖ ≤ √(∑ a, ‖F (b a)‖ ^ 2) := by
  refine F.opNorm_le_bound (Real.sqrt_nonneg _) fun v => ?_
  have hv : F v = ∑ a, b.repr v a • F (b a) := by
    conv_lhs => rw [← b.sum_repr v,map_sum]
    simp only [map_smul]
  have hn : ‖v‖ = √(∑ a, ‖b.repr v a‖ ^ 2) := by
    rw [← b.repr.norm_map v,EuclideanSpace.norm_eq]
  rw [hv,hn,mul_comm]
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_smul]
  exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _

theorem opNorm_frame₂ (F : V →L[ℝ] V →L[ℝ] E) : ‖F‖ ≤ √(∑ a, ∑ c, ‖F (b a) (b c)‖ ^ 2) := by
  refine (opNorm_frame b F).trans (Real.sqrt_le_sqrt (Finset.sum_le_sum fun a _ => ?_))
  exact (pow_le_pow_left₀ (norm_nonneg _) (opNorm_frame b (F (b a))) 2).trans_eq
    (Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _))

end Frame

section Pointwise
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (z : Sphere → E) (σ : Sign)
  (θ : Sphere)

/-- The angular differential of the signed phase in the frame at the angle of the seed. -/
theorem angularD_turned (hz : ContMDiffAt (𝓡 2) 𝓘(ℝ,E) ∞ (fun q => z (seedArgument σ q)) θ) :
    ‖angularD (fun q => z (seedArgument σ q)) θ‖ ≤
      √(∑ a, ‖AngularChain.d z (seedArgument σ θ) (frame (seedArgument σ θ) a)‖ ^ 2) := by
  let F : planeAt (seedArgument σ θ) →L[ℝ] E :=
    (fderiv ℝ (z ∘ Coercivity.radial) (seedArgument σ θ).val).comp
      (planeAt (seedArgument σ θ)).subtypeL
  refine le_trans ?_ (opNorm_frame (frame (seedArgument σ θ)) F)
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg F) fun e => ?_
  rw [PhaseSlab.angularD_radial hz,d_turned,← turnAngle_norm σ θ e]
  exact F.le_opNorm (turnAngle σ θ e)

theorem roundH_turned : ‖PhaseSlab.roundH (fun q => z (seedArgument σ q)) θ‖ ≤
    √(∑ a, ∑ c, ‖AngularChain.H z (seedArgument σ θ) (frame (seedArgument σ θ) a)
      (frame (seedArgument σ θ) c)‖ ^ 2) := by
  refine le_trans ?_ (opNorm_frame₂ (frame (seedArgument σ θ))
    (PhaseSlab.roundH z (seedArgument σ θ)))
  refine ContinuousLinearMap.opNorm_le_bound₂ _ (norm_nonneg _) fun e f => ?_
  rw [PhaseSlab.roundH_apply,H_turned,← turnAngle_norm σ θ e,← turnAngle_norm σ θ f]
  exact (PhaseSlab.roundH z (seedArgument σ θ)).le_opNorm₂ (turnAngle σ θ e) (turnAngle σ θ f)

end Pointwise

/-! ### The cap bounds of an expansion -/

section Bounds
variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}
    {P : Preparation p} {D : CutoffInput p} {hs : D.d.η.toReal ≤ P.threshold} {S Λ a K : ℝ}
    {T : TransportedDatum S} {h : UniformDatum T Λ} {q : Profiles}

/-- The face of level `c` at time zero is the level `-c` of the seed at the angle `-σω`. -/
theorem CapValues.exists_level (hv : CapValues P D hs T) (L : LabelCharts h) (σ : Sign)
    (θ : Sphere) (c : ℝ) : ∃ S₀ : Section (P.U D hs) (seedArgument σ θ) (-c),
      S₀.X = (L.capSection σ θ c).X := by
  refine exists_reflected _ (fun x => ?_) ?_
  · have hx : capSeed T σ (x,θ) = -P.U D hs (x,seedArgument σ θ) := hv.v σ x θ
    rw [hx,neg_neg]
  · rcases signs σ with rfl | rfl
    · exact Or.inr (seedArgument_plus θ)
    · exact Or.inl (seedArgument_minus θ)

/-- The estimates of Theorem `st:a16-optical-cap:traces` for the two signed phases give the cap
bounds on all faces, for any labels. -/
theorem capBounds_expansion (hv : CapValues P D hs T)
    (hl : Tendsto (fun x => T.slab.n (0,x)) (cocompact Space) (𝓝 1)) (ha : 0 ≤ a)
    (hE : ∀ σ, Expansion (capEvolution σ hv hl).fields (P.U D hs) q K a) (L : LabelCharts h) :
    CapBounds L q a (max 1 K) := by
  have hK : K * a ≤ max 1 K * a := mul_le_mul_of_nonneg_right (le_max_right _ _) ha
  have he (σ : Sign) := capEvolution_fields σ hv hl
  have h₀ (x : Space) : ((0:ℝ),x).1 ∈ Icc 0 S := zero_time T
  have hb (σ : Sign) (θ : Sphere) (x : Space) : ContMDiffAt (𝓡 2) 𝓘(ℝ,ℝ) ∞
      (fun ν => (capEvolution σ hv hl).fields.b (seedArgument σ ν) x) θ := by
    have hf : (fun ν => (capEvolution σ hv hl).fields.b (seedArgument σ ν) x) =
        fun ν => (T.phase σ).b (0,x) ν := funext fun ν =>
      (congrFun (congrFun (congrArg Arrays.b (he σ)) ν) x).symm.trans (T.phase_b (h₀ x)).symm
    rw [hf]
    exact PhaseSlab.lapse_smooth (T.phase σ) (h₀ x) (mem_univ θ)
  have hN (σ : Sign) (θ : Sphere) (x : Space) : ContMDiffAt (𝓡 2) 𝓘(ℝ,Space) ∞
      (fun ν => (capEvolution σ hv hl).fields.N (seedArgument σ ν) x) θ := by
    have hf : (fun ν => (capEvolution σ hv hl).fields.N (seedArgument σ ν) x) =
        fun ν => PhaseSlab.normal (T.phase σ) (0,x) ν := funext fun ν =>
      (congrFun (congrFun (congrArg Arrays.N (he σ)) ν) x).symm.trans
        (congrArg Prod.snd (T.phase_N (h₀ x))).symm
    rw [hf]
    exact PhaseSlab.normal_smooth (T.phase σ) (h₀ x) (mem_univ θ)
  have hg (σ : Sign) (θ : Sphere) (c : ℝ) (S₀ : Section (P.U D hs) (seedArgument σ θ) (-c))
      (hX : S₀.X = (L.capSection σ θ c).X) (y) :
      S₀.gamma (capEvolution σ hv hl).fields.g y =
        (L.graphChart σ θ).sectionMatrix (0,(c,y)) := by
    rw [← L.capSection_gamma σ θ c y,congrArg Arrays.g (he σ)]
    refine Matrix.ext fun i j => ?_
    rw [Section.gamma_apply,Section.gamma_apply,Section.Z,Section.Z,Section.Z,Section.Z,hX]
    rfl
  refine ⟨ha,le_max_left _ _,fun σ θ x => ?_,fun σ θ x => ?_,fun σ θ c => ?_,
    fun σ θ c K' Q hQ => ?_⟩
  · refine le_trans ?_ (((hE σ).first (seedArgument σ θ) x).trans hK)
    have h₁ := angularD_turned (fun ν => (capEvolution σ hv hl).fields.b ν x) σ θ (hb σ θ x)
    have h₂ : (fun ν => T.b σ (0,x) ν) =
        fun ν => (capEvolution σ hv hl).fields.b (seedArgument σ ν) x :=
      funext fun ν => congrFun (congrFun (congrArg Arrays.b (he σ)) ν) x
    have h₃ : PhaseSlab.tau (T.phase σ) (0,x) θ =
        (capEvolution σ hv hl).fields.tau (seedArgument σ θ) x :=
      congrFun (congrFun (congrArg Arrays.tau (he σ)) θ) x
    have h₄ : T.V σ (0,x) θ = (capEvolution σ hv hl).fields.N (seedArgument σ θ) x :=
      congrFun (congrFun (congrArg Arrays.N (he σ)) θ) x
    rw [h₂,h₃,h₄,congrFun h₂ θ,Arrays.firstDefect,seedArgument_val,← sub_eq_add_neg]
    refine add_le_add_left (add_le_add_left (add_le_add_right (h₁.trans_eq ?_) _) _) _
    simp only [Real.norm_eq_abs,sq_abs]
    rfl
  · refine le_trans ?_ (((hE σ).second (seedArgument σ θ) x).trans (le_max_right _ _))
    have h₂ : (fun ν => T.V σ (0,x) ν) =
        fun ν => (capEvolution σ hv hl).fields.N (seedArgument σ ν) x :=
      funext fun ν => congrFun (congrFun (congrArg Arrays.N (he σ)) ν) x
    rw [h₂]
    exact add_le_add (angularD_turned (fun ν => (capEvolution σ hv hl).fields.N ν x) σ θ (hN σ θ x))
      (roundH_turned (fun ν => (capEvolution σ hv hl).fields.N ν x) σ θ)
  · obtain ⟨S₀,hX⟩ := hv.exists_level L σ θ c
    obtain ⟨Q,hQ⟩ := (hE σ).plane _ _ S₀
    exact ⟨2,Q,fun y => (hQ y).trans (hg σ θ c S₀ hX y)⟩
  · obtain ⟨S₀,hX⟩ := hv.exists_level L σ θ c
    rw [he σ]
    exact ((expansion_rows (hE σ) S₀ Q fun y => (hQ y).trans (hg σ θ c S₀ hX y).symm).turn hX).mono
      (ENNReal.ofReal_le_ofReal hK)

end Bounds

/-! ### The lemma -/

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}

/-- Lemma `st:fd152-2:cap-traces` for every transported datum with the cap values of an input, whose
initial lapse tends to one, and for any labels. -/
theorem transported_cap_bounds (P : Preparation p) (q : Profiles) :
    ∃ a₃ C : ℝ, 0 < a₃ ∧ a₃ ≤ P.threshold ∧ 1 ≤ C ∧
      ∀ (D : CutoffInput p) (hs : D.d.η.toReal ≤ P.threshold) {S Λ : ℝ} {T : TransportedDatum S}
        (h : UniformDatum T Λ), CapValues P D hs T →
        Tendsto (fun x => T.slab.n (0,x)) (cocompact Space) (𝓝 1) → D.d.η.toReal ≤ a₃ →
        ∀ L : LabelCharts h, CapBounds L q D.d.η.toReal C := by
  obtain ⟨K,ε,-,hε,hP,H⟩ := InitialCap.cap_traces P.seed q
  refine ⟨ε,max 1 K,hε,hP,le_max_left _ _,fun D hs S Λ T h hv hl he L => ?_⟩
  exact capBounds_expansion hv hl ENNReal.toReal_nonneg
    (fun σ => (H D hs P.basis (capEvolution σ hv hl) he).2) L

/-- **Lemma** `st:fd152-2:cap-traces`. For fixed choices there are a threshold `a₃` and a constant C
such that the cap bounds hold with `(ε_in,C)` for all prefix inputs with `ε_in ≤ a₃`, all sizes and
all labels. -/
theorem prefix_cap_bounds (P : Choices p) (q : Profiles) :
    ∃ a₃ C : ℝ, 0 < a₃ ∧ a₃ ≤ P.threshold ∧ 1 ≤ C ∧
      ∀ (D : CutoffInput p) (hs : D.d.η.toReal ≤ P.threshold) {S d Λ : ℝ} {z : Sizes}
        (I : Inputs P D hs S d z) (hc : Compared I.toFramed Λ) (L : I.Labels hc),
        D.d.η.toReal ≤ a₃ → CapBounds L.toLabelCharts q D.d.η.toReal C := by
  obtain ⟨a₃,C,ha,hP,hC,H⟩ := transported_cap_bounds P.toPreparation q
  exact ⟨a₃,C,ha,hP,hC,fun D hs S d Λ z I hc L he => H D hs (I.uniformDatum hc) I.capValues
    (I.limit 0 (left_mem_Icc.mpr I.length.le)) he L.toLabelCharts⟩

end Curvature.Strategy.Provisional
