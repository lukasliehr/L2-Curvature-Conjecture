import Curvature.Aggregation.CapTransfer.FrozenCap
import Curvature.Aggregation.CapTransfer.TestRows

/-!
# The majorants of the second cap

Step 2 of Lemma `st:fd139-1:test-transport`. On the faces of the second cap the symbols of the table
have one Borel majorant `B` with `‖B‖_{own,2} ≤ C D e`. In the derivative rows it is the function of
Lemma `st:p1-source:derivative`. In the coefficient rows it is `(1+|χ|)|Zf|`, by `|f| ≤ K e` and
Hölder's inequality with exponents `4`, `4`.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology
noncomputable section
set_option synthInstance.maxSize 3072

namespace Curvature.Aggregation

open Angular (Space Sphere)
open CapInputs (JointBorel)
open FIO.Face (AngleBounds NormBound prefixSource prefix_ae prefix_chi thetaLength turnLength)
open Optical Optical.AngularGeometry
open Optical.Buffer (ordinaryLength)
open Optical.NormalData (Event)
open TransportCap (Cap)

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p : Initial.Annulus.Parameters A} {C : PrefixChoices p} {S η : ℝ} {X : SignedPrefix C S η}

/-- The own bounds of a prefix at one angle. On every face at this angle the norms of
`χ, d, k, ζ, ∇_N N` in `L^s(dt dA_t)`, `s = 2,4,6`, are at most `K₁η` individually. -/
structure SignedPrefix.OwnFaces (X : SignedPrefix C S η) (K₁ : ℝ) (θ : Sphere) : Prop where
  chi : ∀ (v : ℝ), ∀ s ∈ ({2,4,6} : Set ℝ≥0∞),
    eLpNorm (ordinaryLength X.phase θ .chi) s (X.faceMeasure v θ) ≤ ENNReal.ofReal (K₁ * η)
  d : ∀ (v : ℝ), ∀ s ∈ ({2,4,6} : Set ℝ≥0∞),
    eLpNorm (ordinaryLength X.phase θ .d) s (X.faceMeasure v θ) ≤ ENNReal.ofReal (K₁ * η)
  k : ∀ (v : ℝ), ∀ s ∈ ({2,4,6} : Set ℝ≥0∞),
    eLpNorm (ordinaryLength X.phase θ .k) s (X.faceMeasure v θ) ≤ ENNReal.ofReal (K₁ * η)
  zeta : ∀ (v : ℝ), ∀ s ∈ ({2,4,6} : Set ℝ≥0∞),
    eLpNorm (ordinaryLength X.phase θ .zeta) s (X.faceMeasure v θ) ≤ ENNReal.ofReal (K₁ * η)
  turn : ∀ (v : ℝ), ∀ s ∈ ({2,4,6} : Set ℝ≥0∞),
    eLpNorm (turnLength X.phase θ) s (X.faceMeasure v θ) ≤ ENNReal.ofReal (K₁ * η)

/-- With the pointwise trace bound these are the hypotheses of `st:p1-source:derivative`, with a
constant which covers both. -/
theorem SignedPrefix.OwnFaces.angle_bounds {K K₁ : ℝ} {θ : Sphere} (h : X.OwnFaces K₁ θ)
    (ht : ∀ q : Event, q.1 ∈ Icc 0 S → |X.tau q θ| ≤ K * η) : AngleBounds X (max K K₁) θ := by
  have hη : 0 ≤ η := X.size.1.le
  have h₁ : ENNReal.ofReal (K₁ * η) ≤ ENNReal.ofReal (max K K₁ * η) :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right _ _) hη)
  exact ⟨fun q hq => (ht q hq).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hη),
    fun v s hs => (h.chi v s hs).trans h₁,fun v s hs => (h.d v s hs).trans h₁,
    fun v s hs => (h.k v s hs).trans h₁,fun v s hs => (h.zeta v s hs).trans h₁,
    fun v s hs => (h.turn v s hs).trans h₁⟩

namespace CapTransfer

/-- A jointly Borel function is measurable on every face. -/
theorem joint_face {F : Event → Sphere → ℝ} (hF : JointBorel S F) (v : ℝ) (θ : Sphere) :
    AEStronglyMeasurable (fun q => F q θ) (X.faceMeasure v θ) := by
  have h1 : (X.faceMeasure v θ).restrict (Icc 0 S ×ˢ univ) = X.faceMeasure v θ :=
    Measure.restrict_eq_self_of_ae_mem ((prefix_ae v θ).mono fun q hq => ⟨hq,mem_univ _⟩)
  rw [← h1]
  exact (aemeasurable_restrict_of_measurable_subtype
    (measurableSet_Icc.prod MeasurableSet.univ) (hF.at_angle θ)).aestronglyMeasurable

section Cap

variable {K : ℝ} {hX : X.ComparedAt K} (c : Cap (X.transportAt hX))

/-- A jointly Borel function is a Borel symbol of every cap. -/
theorem joint_symbol_cap {F : Event → Sphere → ℝ} (hF : JointBorel S F) : c.Symbol F :=
  hF.comp (measurable_inclusion (prod_mono subset_rfl (subset_univ _)))

/-- Bounds on all faces of a cap bound the own norm. -/
theorem own_faces {W : Type*} [NormedAddCommGroup W] {F : Event → Sphere → W} {d N : ℝ≥0∞}
    (h : ∀ θ ∈ c.cap, ∀ v, eLpNorm (fun q => F q θ) d (X.faceMeasure v θ) ≤ N) : c.own d F ≤ N :=
  (X.charted.own_le (B := c.cap) c.cap_measurable d F).trans
    (iSup₂_le fun θ hθ => iSup_le fun v => h θ hθ v)

/-- The length of `χ` of the transport slab is the one of the face lists. -/
theorem chi_length {q : Event} (hq : q.1 ∈ Icc 0 S) (θ : Sphere) :
    (X.transportAt hX).size q ((X.transportAt hX).chi q θ) = ordinaryLength X.phase θ .chi q :=
  ((X.charted.ordinary_chi hq θ).trans (X.charted.size_chi hq θ)).symm

/-- The constant of the majorants. -/
def majorantFactor (c₁ K K₀ : ℝ) : ℝ := c₁ * (1 + K * (1 + K₀))

theorem majorantFactor_nonneg {c₁ K₀ : ℝ} (h₁ : 0 ≤ c₁) (hK : 0 ≤ K) (h₀ : 0 ≤ K₀) :
    0 ≤ majorantFactor c₁ K K₀ :=
  mul_nonneg h₁ (add_nonneg zero_le_one (mul_nonneg hK (add_nonneg zero_le_one h₀)))

private theorem factor_ge {c₁ K₀ e : ℝ} (h₁ : 0 ≤ c₁) (hK : 0 ≤ K) (h₀ : 0 ≤ K₀) (he : 0 ≤ e) :
    c₁ * e ≤ majorantFactor c₁ K K₀ * (1 * e) := by
  rw [majorantFactor,one_mul,mul_assoc]
  refine mul_le_mul_of_nonneg_left (le_mul_of_one_le_left he ?_) h₁
  exact le_add_of_nonneg_right (mul_nonneg hK (add_nonneg zero_le_one h₀))

private theorem factor_product {c₁ K₀ e : ℝ} (h₁ : 0 ≤ c₁) (hK : 0 ≤ K) (h₀ : 0 ≤ K₀)
    (he : 0 ≤ e) (hη : 0 ≤ η) (hη' : η ≤ 1) :
    K * e * (c₁ * η) + K₀ * η * (K * e * (c₁ * η)) ≤ majorantFactor c₁ K K₀ * (η * e) := by
  have h2 : 0 ≤ K * e * (c₁ * η) := by positivity
  have h3 : K₀ * η * (K * e * (c₁ * η)) ≤ K₀ * (K * e * (c₁ * η)) :=
    mul_le_mul_of_nonneg_right (mul_le_of_le_one_right h₀ hη') h2
  have h4 : 0 ≤ c₁ * (η * e) := by positivity
  rw [majorantFactor]
  nlinarith

/-- **The majorants of the table.** The function `Bf` is the one of `st:p1-source:derivative`. In
the first three rows `(1+|χ|)|T| ≤ B`, in the last one `|T| ≤ (1+|χ|)B`. -/
theorem exists_majorant {Kf Raff K₀ c₁ : ℝ} (hF : X.FaceInput Kf Raff) (hK₀ : 0 ≤ K₀)
    (hc₁ : 0 ≤ c₁) (hO : ∀ θ ∈ c.cap, AngleBounds X K₀ θ) {r : ℕ}
    (hf : ∀ q : Event, q.1 ∈ Icc 0 S → ∀ θ ∈ c.cap, |X.f r q θ| ≤ K * X.e r)
    {Bf : Event × Sphere → ℝ} (mB : Measurable Bf) (hB : ∀ z, 0 ≤ Bf z)
    (hp : ∀ q : Event, q.1 ∈ Icc 0 S → ∀ θ ∈ c.cap,
      (1 + ordinaryLength X.phase θ .chi q) *
        X.phase.size q θ (one (X.phase.gradP θ (fun q => X.f r q θ) q)) ≤ Bf (q,θ) ∧
      X.phase.size q θ (one (X.phase.gradP θ (fun q => prefixSource X r 0 q θ) q)) ≤
        (1 + ordinaryLength X.phase θ .chi q) * Bf (q,θ))
    (hn : ∀ θ ∈ c.cap, ∀ v, eLpNorm (fun q => Bf (q,θ)) 2 (X.faceMeasure v θ) ≤
      ENNReal.ofReal (c₁ * X.e r))
    (hs : ∀ θ ∈ c.cap, ∀ v, ∀ s ∈ ({2,4,6} : Set ℝ≥0∞),
      eLpNorm (thetaLength X.phase θ) s (X.faceMeasure v θ) ≤ ENNReal.ofReal (c₁ * η) ∧
        eLpNorm (turnLength X.phase θ) s (X.faceMeasure v θ) ≤ ENNReal.ofReal (c₁ * η))
    (s : TestRow) : ∃ B : Event → Sphere → ℝ, c.Symbol B ∧
      c.own 2 B ≤ ENNReal.ofReal (majorantFactor c₁ K K₀ * (s.factor η * X.e r)) ∧
      ∀ q : Event, q.1 ∈ Icc 0 S → ∀ θ ∈ c.cap, 0 ≤ B q θ ∧
        (s ≠ .rate → (1 + (X.transportAt hX).size q ((X.transportAt hX).chi q θ)) *
          |s.length X r q θ| ≤ B q θ) ∧
        (s = .rate → |s.length X r q θ| ≤
          (1 + (X.transportAt hX).size q ((X.transportAt hX).chi q θ)) * B q θ) := by
  have hK : 0 ≤ K := zero_le_one.trans hX.one_le
  have hη := X.size.1.le
  have hη' : η ≤ 1 := X.size.2.trans (by norm_num)
  have he := (X.e_pos r).le
  have hx (q : Event) (θ : Sphere) : 0 ≤ ordinaryLength X.phase θ .chi q :=
    Buffer.ordinaryLength_nonneg X.phase θ .chi q
  have hd (s : TestRow) (h1 : s.factor η = 1) :
      c.own 2 (fun q θ => Bf (q,θ)) ≤
        ENNReal.ofReal (majorantFactor c₁ K K₀ * (s.factor η * X.e r)) := by
    rw [h1]
    exact own_faces c fun θ hθ v => (hn θ hθ v).trans
      (ENNReal.ofReal_le_ofReal (factor_ge hc₁ hK hK₀ he))
  have hm : c.Symbol fun q θ => Bf (q,θ) := mB.comp measurable_subtype_coe
  have hz (s : TestRow) {T : Sphere → Event → ℝ} (h1 : s.factor η = η) (h0 : ∀ θ q, 0 ≤ T θ q)
      (h2 : ∀ q : Event, q.1 ∈ Icc 0 S → ∀ θ, s.length X r q θ = T θ q * |X.f r q θ|)
      (h3 : ∀ θ ∈ c.cap, ∀ v, ∀ s ∈ ({2,4,6} : Set ℝ≥0∞),
        eLpNorm (T θ) s (X.faceMeasure v θ) ≤ ENNReal.ofReal (c₁ * η)) :
      c.Symbol (fun q θ => (1 + (X.transportAt hX).size q ((X.transportAt hX).chi q θ)) *
          s.length X r q θ) ∧
        c.own 2 (fun q θ => (1 + (X.transportAt hX).size q ((X.transportAt hX).chi q θ)) *
          s.length X r q θ) ≤
            ENNReal.ofReal (majorantFactor c₁ K K₀ * (s.factor η * X.e r)) := by
    have hl := joint_symbol_cap c (s.length_borel (X := X) (r := r))
    refine ⟨(measurable_const.add c.symbol_size).mul hl,own_faces c fun θ hθ v => ?_⟩
    have n1 (t : ℝ≥0∞) (ht : t ∈ ({2,4,6} : Set ℝ≥0∞)) :
        NormBound (X.faceMeasure v θ) t (fun q => s.length X r q θ) (K * X.e r * (c₁ * η)) := by
      refine ⟨by positivity,joint_face (s.length_borel (X := X) (r := r)) v θ,?_⟩
      refine (eLpNorm_mono_ae_real (g := fun q => K * X.e r * T θ q)
        ((prefix_ae v θ).mono fun q hq => ?_)).trans
          (FIO.Face.bound_scale (by positivity) (h3 θ hθ v t ht))
      rw [Real.norm_of_nonneg (TestRow.length_nonneg s q θ),h2 q hq θ,mul_comm]
      exact mul_le_mul_of_nonneg_right (hf q hq θ hθ) (h0 θ q)
    haveI := FIO.Face.holder_four
    have n2 := (n1 2 (by simp)).add ((prefix_chi hF (hO θ hθ) v (s := 4) (by simp)).mul (s := 2)
      (n1 4 (by simp))) one_le_two
    rw [h1]
    refine (eLpNorm_congr_ae ((prefix_ae v θ).mono fun q hq => ?_)).trans_le
      (n2.le.trans (ENNReal.ofReal_le_ofReal (factor_product hc₁ hK hK₀ he hη hη')))
    rw [chi_length hq θ]
    ring
  have hc (s : TestRow) (h1 : s ≠ .rate) (q : Event) (hq : q.1 ∈ Icc 0 S) (θ : Sphere) :
      0 ≤ (1 + (X.transportAt hX).size q ((X.transportAt hX).chi q θ)) * s.length X r q θ ∧
        (s ≠ .rate → (1 + (X.transportAt hX).size q ((X.transportAt hX).chi q θ)) *
          |s.length X r q θ| ≤ (1 + (X.transportAt hX).size q ((X.transportAt hX).chi q θ)) *
            s.length X r q θ) ∧
        (s = .rate → |s.length X r q θ| ≤
          (1 + (X.transportAt hX).size q ((X.transportAt hX).chi q θ)) *
            ((1 + (X.transportAt hX).size q ((X.transportAt hX).chi q θ)) *
              s.length X r q θ)) := by
    refine ⟨?_,fun _ => ?_,fun h => absurd h h1⟩
    · rw [chi_length hq θ]
      exact mul_nonneg (add_nonneg zero_le_one (hx q θ)) (TestRow.length_nonneg s q θ)
    · rw [abs_of_nonneg (TestRow.length_nonneg s q θ)]
  cases s with
  | gradient =>
    refine ⟨fun q θ => Bf (q,θ),hm,hd .gradient rfl,fun q hq θ hθ =>
      ⟨hB _,fun _ => ?_,fun h => nomatch h⟩⟩
    rw [abs_of_nonneg (TestRow.length_nonneg _ q θ),TestRow.length_gradient hq θ,
      chi_length hq θ]
    exact (hp q hq θ hθ).1
  | rate =>
    refine ⟨fun q θ => Bf (q,θ),hm,hd .rate rfl,fun q hq θ hθ =>
      ⟨hB _,fun h => absurd rfl h,fun _ => ?_⟩⟩
    rw [abs_of_nonneg (TestRow.length_nonneg _ q θ),TestRow.length_rate hq θ,chi_length hq θ]
    exact (hp q hq θ hθ).2
  | shear =>
    obtain ⟨h1,h2⟩ := hz .shear rfl (fun θ q => FIO.Face.thetaLength_nonneg X.phase θ q)
      (fun q hq θ => TestRow.length_shear hq θ) fun θ hθ v s h => (hs θ hθ v s h).1
    exact ⟨_,h1,h2,fun q hq θ _ => hc .shear (fun h => nomatch h) q hq θ⟩
  | turn =>
    obtain ⟨h1,h2⟩ := hz .turn rfl (fun θ q => FIO.Face.turnLength_nonneg X.phase θ q)
      (fun q hq θ => TestRow.length_turn hq θ) fun θ hθ v s h => (hs θ hθ v s h).2
    exact ⟨_,h1,h2,fun q hq θ _ => hc .turn (fun h => nomatch h) q hq θ⟩

end Cap

end CapTransfer

end Curvature.Aggregation
