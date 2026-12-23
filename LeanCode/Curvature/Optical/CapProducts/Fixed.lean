import Curvature.Optical.CapProducts.CapDatum

/-!
# Physical scalar and fixed-time tensor caps

Theorem `st:a19-cap-products:fixed`. The weighted integrals of an annular datum h are the integrals
of the unweighted datum `η_ν h` of the cap, whose norm is at most the mass `γ_ν(h)`. Hence the
estimates of the tensor powers hold with the mass. A bounded Borel multiplier on the annular cap and
the factor `λ/Λ` replace the datum by another one, whose mass is larger by the bound of the
multiplier and by two.
-/

open Filter MeasureTheory Module Set
open scoped ENNReal Topology
noncomputable section
set_option maxHeartbeats 480000
set_option synthInstance.maxSize 3072
set_option maxSynthPendingDepth 3

namespace Curvature.Optical.CapProducts

open Aggregation.Spectral (annulus)
open Angular (Space Sphere)
open Buffer Buffer.FixedData
open PhaseSlab (complexDu size)

variable {q : FixedChoices} {S η : ℝ}

/-- The estimates of Theorem `st:a19-cap-products:fixed` for a family `G ↦ T(G)` of integrals, with
a number N in place of the mass. The symbols are `1` and `b⁻¹` of size one, `c` of size η, and
`b^a f_p` of size `ηκ₀^p` for `a ∈ F`. The norms use `dμ_t`, `dV` and the observer lengths. -/
structure FixedCap (D : FixedData q S η) (F : Finset ℝ) (C : ℝ) (T : CapFamily) (N : ℝ) : Prop where
  /-- `‖A_c h‖_{L²(dV)} ≤ Cηγ`. -/
  bulk : D.bulkNorm (fun p => ‖T ℂ (fun p θ => (PhaseSlab.amplitude D.phase p θ : ℂ)) p‖ₑ) ≤
    ENNReal.ofReal (C*η*N)
  /-- `sup_t (‖A_{du}(t)h‖_{2,t} + ‖A_1(t)h‖_{2,t}) ≤ Cγ`. -/
  slices : (⨆ t ∈ Icc 0 S,
    (D.sliceNorm t (fun p => ENNReal.ofReal (size D.slab p (T _ (complexDu D.phase) p))) +
      D.sliceNorm t (fun p => ‖T ℂ (fun _ _ => 1) p‖ₑ))) ≤ ENNReal.ofReal (C*N)
  /-- `‖A_{Gw^{⊗k}}(t)h‖_{2,t} + ‖A_{Gw^{⊗k}}h‖_{L²(dV)} ≤ C E_G (6Hc_*)^k (1+k) γ`. -/
  power : ∀ G E, Symbol D F G E → PowerBound D T C E N G
  /-- An additional factor `|w|²` costs `3√3(6Hc_*)²`. -/
  square : ∀ G E, Symbol D F G E → PowerBound D T (3*√3*(6*q.H*D.cs)^2*C) E N (squared D G)

variable {D : FixedData q S η} {F : Finset ℝ} {C N N' : ℝ} {T T' : CapFamily}

/-- The scalar symbols are amplitudes, and their integrals have the length of the tensor power of
rank zero. -/
theorem Symbol.scalar {G : ℝ × Space → Sphere → ℝ} {E : ℝ} (h : Symbol D F G E) :
    D.Amplitude (fun p θ => ((G p θ : ℝ) : ℂ)) ∧ ∀ g : D.Data, ∀ p ∈ region S,
      ‖D.op (fun p θ => ((G p θ : ℝ) : ℂ)) g p‖ₑ =
        ‖D.op (D.tensor 0 fun p θ => ((G p θ : ℝ) : ℂ)) g p‖ₑ := by
  let I₀ : Fin 0 → Fin 3 := Fin.elim0
  let π₀ : (PiLp 2 fun _ : Fin 0 → Fin 3 => ℂ) →L[ℂ] ℂ := PiLp.proj 2 (fun _ => ℂ) I₀
  have t0 (p : ℝ × Space) (θ : Sphere) :
      π₀ (D.tensor 0 (fun p θ => ((G p θ : ℝ) : ℂ)) p θ) = ((G p θ : ℝ) : ℂ) :=
    D.tensor_zero (fun p θ => ((G p θ : ℝ) : ℂ)) p θ I₀
  have s0 (X : PiLp 2 fun _ : Fin 0 → Fin 3 => ℂ) : ‖π₀ X‖ = ‖X‖ := by
    have h2 : ‖X‖^2 = ‖π₀ X‖^2 := by
      rw [PiLp.norm_sq_eq_of_L2,Fintype.sum_unique]
      exact congrArg (fun I => ‖X I‖^2) (Subsingleton.elim _ _)
    exact ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h2).symm
  have h1 := amplitude_map D (h.tensor_amplitude 0) π₀
  refine ⟨?_,fun g p hp => ?_⟩
  · have h2 : (fun p θ => ((G p θ : ℝ) : ℂ)) =
        fun p θ => π₀ (D.tensor 0 (fun p θ => ((G p θ : ℝ) : ℂ)) p θ) :=
      funext fun p => funext fun θ => (t0 p θ).symm
    rw [h2]
    exact h1
  · have h2 := op_map D (h.tensor_amplitude 0) g hp π₀ (Z := fun p θ => ((G p θ : ℝ) : ℂ))
      fun θ _ => (t0 p θ).symm
    rw [h2,← ofReal_norm,← ofReal_norm,s0]

/-! ### Transfer to other families -/

/-- Two families agree if they have the same values on the slab for all amplitudes. -/
def Agree (D : FixedData q S η) (T T' : CapFamily) : Prop :=
  ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    (G : ℝ × Space → Sphere → V), D.Amplitude G → ∀ p ∈ region S, T' V G p = T V G p

theorem PowerBound.transfer {G : ℝ × Space → Sphere → ℝ} {E : ℝ} (H : PowerBound D T C E N G)
    (hT : Agree D T T') (hG : ∀ k, D.Amplitude (D.tensor k fun p θ => ((G p θ : ℝ) : ℂ)))
    (hC : 0 ≤ C) (hE : 0 ≤ E) (hN : N ≤ N') : PowerBound D T' C E N' G := fun k t ht => by
  have hH := FixedInput.H_pos q
  have hc := D.cs_mem.1
  have h1 : ∀ p ∈ region S, ‖T' _ (D.tensor k fun p θ => ((G p θ : ℝ) : ℂ)) p‖ₑ =
      ‖T _ (D.tensor k fun p θ => ((G p θ : ℝ) : ℂ)) p‖ₑ :=
    fun p hp => congrArg _ (hT _ _ (hG k) p hp)
  rw [sliceNorm_congr D ht h1,bulkNorm_congr D h1]
  refine (H k t ht).trans (ENNReal.ofReal_le_ofReal ?_)
  gcongr

/-- The estimates depend only on the values of the integrals on the slab, and they are monotone in
the number N. -/
theorem FixedCap.transfer (H : FixedCap D F C T N) (hT : Agree D T T') (hC : 0 ≤ C)
    (hN : N ≤ N') : FixedCap D F C T' N' where
  bulk := by
    have hη := (Symbol.amplitude (D := D) (F := F)).size_nonneg
    rw [bulkNorm_congr D fun p hp => congrArg _ (hT _ _ (Symbol.amplitude (F := F)).scalar.1 p hp)]
    refine H.bulk.trans (ENNReal.ofReal_le_ofReal ?_)
    gcongr
  slices := by
    refine (iSup₂_le fun t ht => ?_).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hN hC))
    have h1 : D.Amplitude (fun _ _ => (1:ℂ)) := by
      have h2 := (Symbol.one (D := D) (F := F)).scalar.1
      simpa only [Complex.ofReal_one] using h2
    rw [sliceNorm_congr D ht fun p hp => congrArg _ (congrArg _ (hT _ _ (du_amplitude D) p hp)),
      sliceNorm_congr D ht fun p hp => congrArg _ (hT _ _ h1 p hp)]
    exact (le_iSup₂ (f := fun t (_ : t ∈ Icc 0 S) =>
      D.sliceNorm t (fun p => ENNReal.ofReal (size D.slab p (T _ (complexDu D.phase) p))) +
        D.sliceNorm t (fun p => ‖T ℂ (fun _ _ => 1) p‖ₑ)) t ht).trans H.slices
  power G E h := (H.power G E h).transfer hT h.tensor_amplitude hC h.size_nonneg hN
  square G E h := (H.square G E h).transfer hT h.squared_amplitude (by
    have hH := FixedInput.H_pos q
    have hc := D.cs_mem.1
    positivity) h.size_nonneg hN

/-! ### The estimates -/

/-- The estimates for the unweighted data of the cap. -/
theorem fixed_family (q : FixedChoices) (F : Finset ℝ) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {S η : ℝ} (D : FixedData q S η) (g : D.Data), FixedCap D F C (family D g) ‖g‖ := by
  obtain ⟨C₂,h1,h2⟩ := tensor_powers q F
  have h0 : 0 ≤ C₂ := zero_le_one.trans h1
  refine ⟨2*C₂,by linarith,fun {S η} D g => ?_⟩
  obtain ⟨h3,-,h4⟩ := h2 D g
  have hH := FixedInput.H_pos q
  have hc := D.cs_mem.1
  have hg := norm_nonneg g
  have hS : (0:ℝ) ∈ Icc 0 S := ⟨le_rfl,D.pos.le⟩
  have h5 : ∀ G E, Symbol D F G E → PowerBound D (family D g) (2*C₂) E ‖g‖ G :=
    fun G E h k t ht => ((h3 G E h).1 k t ht).trans (ENNReal.ofReal_le_ofReal (by
      have hE := h.size_nonneg
      gcongr
      linarith))
  refine ⟨?_,?_,h5,fun G E h => h.squared_bound (by linarith) hg g (h5 G E h)⟩
  · have h6 := le_add_self.trans (h5 _ _ (Symbol.amplitude (D := D) (F := F)) 0 0 hS)
    refine ((bulkNorm_congr D ((Symbol.amplitude (D := D) (F := F)).scalar.2 g)).trans_le
      h6).trans_eq (congrArg _ ?_)
    rw [pow_zero,Nat.cast_zero]
    ring
  · refine iSup₂_le fun t ht => ?_
    have h6 := (sliceNorm_congr D ht ((Symbol.one (D := D) (F := F)).scalar.2 g)).trans_le
      (le_self_add.trans ((h3 _ _ (Symbol.one (D := D) (F := F))).1 0 t ht))
    simp only [Complex.ofReal_one] at h6
    refine (add_le_add (h4 t ht) h6).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    rw [pow_zero,Nat.cast_zero]
    ring

/-- The weighted integrals agree with the integrals of the unweighted datum `η_ν h`. -/
theorem CapDatum.agree (E : CapDatum D) : Agree D (family D E.class') E.op :=
  fun _ _ _ _ _ hG _ hp => (E.op_class hG hp).2

/-- Theorem `st:a19-cap-products:fixed`. The constant depends only on the fixed choices and the
finite list F. It serves every input, every cap radius `δ = c_*Λ^{-1/2}` with
`0 < c_* ≤ min(1/8,c_F,1/(4H))`, every integer `j ≥ 0`, every centre, every Borel weight `η_ν` and
every annular datum. A Borel multiplier m on the annular cap, extended by zero, costs the bound of
`|m|`. The factor `λ/Λ` costs two, and the factor `|w|²` costs `3√3(6Hc_*)²`, also together. -/
theorem fixed_caps (q : FixedChoices) (F : Finset ℝ) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {S η : ℝ} (D : FixedData q S η) (E : CapDatum D),
      FixedCap D F C E.op E.γ ∧ FixedCap D F C E.radial.op (2*E.γ) ∧
      ∀ (m : Space → ℂ) (s : ℝ) (hm : Measurable (D.sector.restrict m))
        (hs : ∀ ξ ∈ D.sector, ‖m ξ‖ ≤ s),
          FixedCap D F C (E.multiple m s hm hs).op (s*E.γ) ∧
          FixedCap D F C (E.multiple m s hm hs).radial.op (2*(s*E.γ)) := by
  obtain ⟨C,h1,h2⟩ := fixed_family q F
  have h0 : 0 ≤ C := zero_le_one.trans h1
  refine ⟨C,h1,fun {S η} D E => ?_⟩
  have h3 (E : CapDatum D) {N : ℝ} (hN : E.γ ≤ N) : FixedCap D F C E.op N :=
    (h2 D E.class').transfer E.agree h0 (E.class_norm.trans hN)
  refine ⟨h3 E le_rfl,h3 _ E.radial_γ,fun m s hm hs => ⟨h3 _ (E.multiple_γ m s hm hs),h3 _ ?_⟩⟩
  exact (CapDatum.radial_γ _).trans
    (mul_le_mul_of_nonneg_left (E.multiple_γ m s hm hs) zero_le_two)

/-- All integrals in the theorem converge absolutely, at every point of the slab. -/
theorem CapDatum.convergence (E : CapDatum D) {p : ℝ × Space} (hp : p ∈ region S) :
    IntegrableOn (E.density (complexDu D.phase) p) (annulus (2^D.j)) ∧
    ∀ G e, Symbol D F G e →
      IntegrableOn (E.density (fun p θ => ((G p θ : ℝ) : ℂ)) p) (annulus (2^D.j)) ∧ ∀ k,
        IntegrableOn (E.density (D.tensor k fun p θ => ((G p θ : ℝ) : ℂ)) p) (annulus (2^D.j)) ∧
        IntegrableOn (E.density (D.tensor k fun p θ => ((squared D G p θ : ℝ) : ℂ)) p)
          (annulus (2^D.j)) :=
  ⟨(E.op_class (du_amplitude D) hp).1,fun _ _ h => ⟨(E.op_class h.scalar.1 hp).1,fun k =>
    ⟨(E.op_class (h.tensor_amplitude k) hp).1,(E.op_class (h.squared_amplitude k) hp).1⟩⟩⟩

end Curvature.Optical.CapProducts
