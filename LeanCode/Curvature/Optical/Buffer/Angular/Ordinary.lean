import Curvature.Optical.Buffer.Angular.OrdinaryFamily

/-!
# Ordinary derivatives on a prepared face, `st:fd115-1:ordinary`

On every face of the prepared buffer the fields `𝓛 = (χ,k_P,ζ,κ,κ̄,d,ν,d_Pb,∇N,τ)` have section
norms in L² and L⁴ of size `Cη`, and so do the traces of `Bτ`, the sections of
`Bb,Bτ,d_Pτ,∇b,∇τ,k,𝔞`, the energies `E₀(χ),E₀(ζ)`, the bulk norms of `D_B^Pχ̂,D_B^Pχ,dc` and the
suprema of `τ,c`. The broad ordinary lemma on the level `-v` of `U₋` gives the primary fields.
For `∇τ` the equation `Lτ = -|χ|²-dτ` and `‖|χ|²‖₂ = ‖χ‖₄²` are used, together with `η² ≤ η`.
-/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Manifold NNReal
noncomputable section

namespace Curvature.Optical.Buffer

open Angular (Space Sphere planeAt)
open AngularGeometry AngularGeometry.NormalSlab
open Cylinder (Base domain)
open FixedFace (Dominated full)
open NormalData (minus)
open PhaseSlab (amplitude)
open Sharp (X)
open Sharp.Frame (SlabField Smooth)
open scoped Curvature.Optical.FixedFace

namespace Face

variable (f : Face) {S Λ : ℝ} (B : BufferSlab S Λ)

/-- `‖F²‖_{L²(P_t)} = ‖F‖_{L⁴(P_t)}²`. -/
theorem sectionPower_sq (G : ℝ × Space → ℝ≥0∞) (t : ℝ) :
    f.sectionPower B 2 (fun p => G p ^ 2) t = f.sectionPower B 4 G t ^ 2 := by
  have h := eLpNorm_enorm_rpow (μ := f.area B t) (p := 2) (fun x => G (t,x)) (q := 2) two_pos
  have h₂ : (2:ℝ≥0∞) * ENNReal.ofReal 2 = 4 := by
    rw [ENNReal.ofReal_ofNat]
    norm_num
  rw [h₂] at h
  simp only [enorm_eq_self,ENNReal.rpow_two] at h
  exact h

/-! ### The terms of the sum -/

section Terms

variable {f B}

theorem field_le_sum (i : Fin 10) {t : ℝ} (ht : t ∈ Icc 0 S) :
    f.sectionPower B 2 (f.ordinary B (fieldList i)) t +
      f.sectionPower B 4 (f.ordinary B (fieldList i)) t ≤ f.ordinarySum B := by
  have h := (parts_le (parts_le (parts_le (parts_le (parts_le
    (le_refl (f.ordinarySum B))).1).1).1).1).1
  refine le_trans ?_ ((Finset.single_le_sum (f := fun i => ⨆ t ∈ Icc 0 S,
    (f.sectionPower B 2 (f.ordinary B (fieldList i)) t +
      f.sectionPower B 4 (f.ordinary B (fieldList i)) t)) (fun _ _ => zero_le)
        (Finset.mem_univ i)).trans h)
  exact le_iSup₂ (f := fun t (_ : t ∈ Icc 0 S) =>
    f.sectionPower B 2 (f.ordinary B (fieldList i)) t +
      f.sectionPower B 4 (f.ordinary B (fieldList i)) t) t ht

theorem derivative_le_sum (i : Fin 7) {t : ℝ} (ht : t ∈ Icc 0 S) :
    f.sectionPower B 2 (f.ordinary B (derivativeList i)) t ≤ f.ordinarySum B := by
  have h := (parts_le (parts_le (parts_le (parts_le (le_refl (f.ordinarySum B))).1).1).1).2
  refine le_trans ?_ ((le_iSup₂ (f := fun t (_ : t ∈ Icc 0 S) => ∑ i,
    f.sectionPower B 2 (f.ordinary B (derivativeList i)) t) t ht).trans h)
  exact Finset.single_le_sum (f := fun i => f.sectionPower B 2 (f.ordinary B (derivativeList i)) t)
    (fun _ _ => zero_le) (Finset.mem_univ i)

/-- The trace of `Bτ`, the two energies and the three bulk norms. -/
theorem bulk_le_sum : f.normT B (f.ordinary B .Btau) ≤ f.ordinarySum B ∧
    f.firstEnergy B .chi .nablaChi .Lchi + f.firstEnergy B .zeta .nablaZeta .Lzeta ≤
      f.ordinarySum B ∧
    f.norm₂ B (f.ordinary B .BchiHat) + f.norm₂ B (f.ordinary B .Bchi) +
      f.norm₂ B (f.ordinary B .dc) ≤ f.ordinarySum B :=
  have h := le_refl (f.ordinarySum B)
  ⟨(parts_le (parts_le (parts_le (parts_le (parts_le h).1).1).1).1).2,
    (parts_le (parts_le (parts_le h).1).1).2,(parts_le (parts_le h).1).2⟩

theorem sup_le_sum {p : ℝ × Space} (hp : p ∈ f.sheet B) :
    f.ordinary B .tau p ≤ f.ordinarySum B ∧ f.ordinary B .c p ≤ f.ordinarySum B :=
  have h := parts_le (parts_le (le_refl (f.ordinarySum B))).2
  ⟨(le_iSup₂ (f := fun p (_ : p ∈ f.sheet B) => f.ordinary B .tau p) p hp).trans h.1,
    (le_iSup₂ (f := fun p (_ : p ∈ f.sheet B) => f.ordinary B .c p) p hp).trans h.2⟩

end Terms

/-- The three identities for the phase on a face, at both caps too. -/
structure Identities : Prop where
  lapse : ∀ p ∈ f.sheet B, diff (Time.Domain.closedInterval B.pos) (fun q => B.phase.b q f.θ) p
    (B.phase.L p f.θ) = -(B.phase.b p f.θ * (B.phase.jet p f.θ).d)
  trace : ∀ p ∈ f.sheet B, diff (Time.Domain.closedInterval B.pos)
    (fun q => PhaseSlab.tau B.phase q f.θ) p (B.phase.L p f.θ) =
      -B.phase.size p f.θ (two (B.phase.jet p f.θ).chi) ^ 2 -
        (B.phase.jet p f.θ).d * PhaseSlab.tau B.phase p f.θ
  wave : ∀ p ∈ f.sheet B, amplitude B.phase p f.θ =
    -SlabCalculus.box B.slab (B.phase.phase f.θ) p

end Face

namespace SignedFace

variable {K Λ : ℝ}

section One

variable (F : SignedFace K Λ) {p : ℝ × Space}

theorem identities : F.face.Identities F.B where
  lapse p hp := outgoing_lapse F.B.phase F.face.θ hp.1
  trace p hp := by
    have hs := F.same (F.face.a 0) (F.face.a.orthonormal.1 0)
    have h₁ : diff (Time.Domain.closedInterval F.B.pos)
        (fun q => PhaseSlab.tau F.I.wave q F.face.θ) p =
        diff (Time.Domain.closedInterval F.B.pos)
          (fun q => PhaseSlab.tau F.B.phase q F.face.θ) p :=
      diff_same (E := Space) (fun q hq => hs.tau hq F.face.θ) hp.1
    have h₂ : F.I.wave.L p F.face.θ = F.B.phase.L p F.face.θ := hs.L hp.1 F.face.θ
    have h₃ : F.I.wave.jet p F.face.θ = F.B.phase.jet p F.face.θ := hs.jet hp.1 F.face.θ
    have h₄ : PhaseSlab.tau F.I.wave p F.face.θ = PhaseSlab.tau F.B.phase p F.face.θ :=
      hs.tau hp.1 F.face.θ
    have h₅ := hs.size hp.1 F.face.θ (two (F.B.phase.jet p F.face.θ).chi)
    have h := F.I.opposite.outgoing_tau (p := p) ⟨hp.1,mem_univ _⟩
    change diff (Time.Domain.closedInterval F.B.pos) (fun q => PhaseSlab.tau F.I.wave q F.face.θ) p
      (F.I.wave.L p F.face.θ) = -F.I.wave.size p F.face.θ
        (two (F.I.wave.jet p F.face.θ).chi) ^ 2 - (F.I.wave.jet p F.face.θ).d *
          PhaseSlab.tau F.I.wave p F.face.θ at h
    rw [h₁,h₂,h₃,h₄] at h
    exact h.trans (congrArg (fun r : ℝ => -r ^ 2 - _) h₅)
  wave p hp := by
    rw [box_phase F.B.phase F.face.θ hp.1,neg_neg]

/-- `|τ| ≤ h+K_bη ≤ 2K_bη` on the face. -/
theorem tau_sup (hp : p ∈ F.face.sheet F.B) :
    |PhaseSlab.tau F.B.phase p F.face.θ| ≤ 2*K*F.η := by
  have hK : 0 ≤ K*F.η := mul_nonneg (zero_le_one.trans F.broad.one_le) F.size.1.le
  have h₁ := (parts_le (parts_le
    (F.broad.faceData minus F.face.a (-F.face.v)).firstEnergySize).1).2
  have h₂ : F.h + K*F.η ≤ 2*K*F.η := by linarith [F.ray]
  have h₃ (y : ℝ × X) (hy : y ∈ domain F.S) :
      F.I.leaf.length (F.I.coords.onFace F.I.level F.I.coords.tau) y ≤ 2*K*F.η :=
    (le_abs_self _).trans (F.I.leaf.bound (F.I.leaf.length_continuous F.I.length_tau.smooth)
      (by linarith) (h₁.trans (ENNReal.ofReal_le_ofReal h₂)) hy)
  exact (ENNReal.ofReal_le_ofReal_iff (by linarith)).mp
    ((F.represents F.I.length_tau).sup_le h₃ hp)

/-- The four functions which control `∇τ`. -/
def gradtauTerm (j : Fin 4) : ℝ × Space → ℝ≥0∞ :=
  ![F.face.ordinary F.B .dPtau,F.face.ordinary F.B .Btau,
    fun q => F.face.ordinary F.B .chi q ^ 2,F.face.ordinary F.B .d] j

/-- `|∇τ| ≤ |d_Pτ| + (|Bτ| + |χ|² + |d||τ|)/2`, with `|τ| ≤ 2K_b`. -/
theorem gradtau_le (hp : p ∈ F.face.sheet F.B) : F.face.ordinary F.B .gradtau p ≤
    ((1+2*K).toNNReal : ℝ≥0) * ∑ j, F.gradtauTerm j p := by
  have hK : 0 ≤ K := zero_le_one.trans F.broad.one_le
  have h₁ := gradient_le F.B.phase F.face.θ hp.1 (f := fun q => PhaseSlab.tau F.B.phase q F.face.θ)
    (PhaseSlab.joint_slab (PhaseSlab.joint_tau F.B.phase) (mem_univ F.face.θ))
  rw [F.identities.trace p hp] at h₁
  have h₂ : |PhaseSlab.tau F.B.phase p F.face.θ| ≤ 2*K :=
    (F.tau_sup hp).trans (mul_le_of_le_one_right (by linarith) F.size.2)
  set x := F.B.phase.size p F.face.θ (two (F.B.phase.jet p F.face.θ).chi)
  set d := (F.B.phase.jet p F.face.θ).d
  set τ := PhaseSlab.tau F.B.phase p F.face.θ
  have h₃ : |-x^2 - d*τ| ≤ x^2 + 2*K*|d| := by
    refine (abs_sub _ _).trans ?_
    rw [abs_neg,abs_of_nonneg (sq_nonneg x),abs_mul]
    nlinarith [mul_le_mul_of_nonneg_left h₂ (abs_nonneg d)]
  have h₄ := ordinaryLength_nonneg F.B.phase F.face.θ .dPtau p
  have h₅ := ordinaryLength_nonneg F.B.phase F.face.θ .Btau p
  have h₆ : ordinaryLength F.B.phase F.face.θ .gradtau p ≤ (1+2*K) *
      (ordinaryLength F.B.phase F.face.θ .dPtau p + ordinaryLength F.B.phase F.face.θ .Btau p +
        x^2 + |d|) := by
    refine h₁.trans ?_
    change ordinaryLength F.B.phase F.face.θ .dPtau p +
      (|-x^2 - d*τ| + ordinaryLength F.B.phase F.face.θ .Btau p)/2 ≤ _
    nlinarith [mul_nonneg hK h₄,mul_nonneg hK h₅,mul_nonneg hK (sq_nonneg x),
      mul_nonneg hK (abs_nonneg d),sq_nonneg x,abs_nonneg d]
  have hx : 0 ≤ x := F.B.phase.size_nonneg _
  refine (ENNReal.ofReal_le_ofReal h₆).trans_eq ?_
  rw [ENNReal.ofReal_mul (by linarith),Fin.sum_univ_four,
    ENNReal.ofReal_add (by positivity) (abs_nonneg d),ENNReal.ofReal_add (by positivity)
      (sq_nonneg x),ENNReal.ofReal_add h₄ h₅,ENNReal.ofReal_pow hx]
  rfl

end One

/-! ### The primary fields -/

theorem tame_first (i : Fin 7) : Tame K Λ (![.chi,.zeta,.kappa,.kappaBar,.d,.nu,.kP] i) :=
  tame_of fun F => F.represents (F.I.length_first i)

theorem tame_tau : Tame K Λ .tau := tame_of fun F => F.represents F.I.length_tau
theorem tame_Bb : Tame K Λ .Bb := tame_of fun F => F.represents F.I.length_Bb
theorem tame_Btau : Tame K Λ .Btau := tame_of fun F => F.represents F.I.length_Btau
theorem tame_dPtau : Tame K Λ .dPtau := tame_of fun F => F.represents F.I.length_dPtau
theorem tame_dPc : Tame K Λ .dPc := tame_of fun F => F.represents F.I.length_dPc
theorem tame_Lc : Tame K Λ .Lc := tame_of fun F => F.represents F.I.length_Lc
theorem tame_Bc : Tame K Λ .Bc := tame_of fun F => F.represents F.I.length_Bc
theorem tame_BchiHat : Tame K Λ .BchiHat := tame_of fun F => F.represents F.I.length_BchiHat

theorem Represents.ray_continuous {F : SignedFace K Λ} {G : ℝ × Space → ℝ≥0∞} {r : ℕ}
    {H : SlabField 0 r} (h : F.Represents G H) (y : X) :
    ContinuousOn (fun t => G (F.face.chart F.B (t,y))) (Icc 0 F.S) :=
  (ENNReal.continuous_ofReal.comp_continuousOn ((F.I.leaf.length_continuous h.smooth).comp
    (continuous_id.prodMk continuous_const).continuousOn fun _ ht => ⟨ht,mem_univ _⟩)).congr
      fun _ ht => h.chart ht y

/-- The energy `E₀` of a field from that of the leaf. -/
theorem first_energy {m m₁ m₂ : OrdinaryLength} {r : ℕ}
    {H : SignedFace K Λ → SlabField 0 r}
    (h : ∀ F : SignedFace K Λ, F.Represents (F.face.ordinary F.B m) (H F))
    (h₁ : ∀ F : SignedFace K Λ, F.Represents (F.face.ordinary F.B m₁) (F.I.leaf.gradient (H F)))
    (h₂ : ∀ F : SignedFace K Λ, F.Represents (F.face.ordinary F.B m₂) (F.I.leaf.DL (H F)))
    (hE : (fun F : SignedFace K Λ => F.I.leaf.E₀ (H F)) ≲ etaSize)
    (hs : sect (K := K) (Λ := Λ) 2 m ≲ etaSize ∧ sect (K := K) (Λ := Λ) 4 m ≲ etaSize) :
    (fun F : SignedFace K Λ => F.face.firstEnergy F.B m m₁ m₂) ≲ etaSize := by
  have hp (F : SignedFace K Λ) := parts_le (parts_le (parts_le (parts_le
    (le_refl (F.I.leaf.E₀ (H F)))).1).1).1
  have hq (F : SignedFace K Λ) := (parts_le (parts_le (parts_le
    (le_refl (F.I.leaf.E₀ (H F)))).1).1).2
  have h₀ (F : SignedFace K Λ) : (0:ℝ) ∈ Icc 0 F.S := ⟨le_rfl,F.B.pos.le⟩
  exact (((((bulk_of h (.le_of (fun F => (hp F).1) hE)).add
    (bulk_of h₁ (.le_of (fun F => (hp F).2) hE))).add
      (bulk_of h₂ (.le_of hq hE))).add (.le_of (fun F => le_sect 2 m F (h₀ F)) hs.1)).add
        (.le_of (fun F => le_sect 4 m F (h₀ F)) hs.2))

/-- The estimate over all faces with the constants K and Λ. -/
theorem ordinary_estimate (hK : 1 ≤ K) (hΛ : 1 ≤ Λ) :
    (fun F : SignedFace K Λ => F.face.ordinarySum F.B) ≲ etaSize := by
  obtain ⟨hf,hE₁,hE₂,hH,hT,hB,hb,hc₁,hc₂,hc₃⟩ := broad_bounds hK hΛ
  have h₂ : (2:ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  have h₄ : (4:ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  have l₂ : (1:ℝ≥0∞) ≤ 2 := one_le_two
  have l₄ : (1:ℝ≥0∞) ≤ 4 := by norm_num
  have first (i : Fin 7) {q : ℝ≥0∞} (hq : q = 2 ∨ q = 4) :
      sect (K := K) (Λ := Λ) q (![.chi,.zeta,.kappa,.kappaBar,.d,.nu,.kP] i) ≲ etaSize := by
    rcases hq with rfl | rfl
    · exact sect_of (fun F => F.represents (F.I.length_first i)) l₂ h₂ (hf i).1
    · exact sect_of (fun F => F.represents (F.I.length_first i)) l₄ h₄ (hf i).2
  have tc : Tame K Λ .chi := tame_first 0
  have tz : Tame K Λ .zeta := tame_first 1
  have tk : Tame K Λ .kappa := tame_first 2
  have tl : Tame K Λ .kappaBar := tame_first 3
  have td : Tame K Λ .d := tame_first 4
  have tn : Tame K Λ .nu := tame_first 5
  have tp : Tame K Λ .kP := tame_first 6
  have fields (i : Fin 10) {q : ℝ≥0∞} (hq : q = 2 ∨ q = 4) :
      sect (K := K) (Λ := Λ) q (fieldList i) ≲ etaSize := by
    have l : 1 ≤ q := by rcases hq with rfl | rfl <;> assumption
    fin_cases i
    · exact first 0 hq
    · exact first 6 hq
    · exact first 1 hq
    · exact first 2 hq
    · exact first 3 hq
    · exact first 4 hq
    · exact first 5 hq
    · exact sect_list ![.zeta,.kappa] l (by intro j; fin_cases j <;> assumption)
        (by intro j; fin_cases j; exacts [first 1 hq,first 2 hq])
          fun F p hp => F.face.dPb_list hp F.charts
    · exact sect_list ![.chi,.kP,.kappa,.zeta] l (by intro j; fin_cases j <;> assumption)
        (by intro j; fin_cases j; exacts [first 0 hq,first 6 hq,first 2 hq,first 1 hq])
          fun F p hp => F.face.gradN_list hp
    · exact sect_list ![.chi] l (by intro j; fin_cases j; assumption)
        (by intro j; fin_cases j; exact first 0 hq) fun F p hp => F.face.tau_list hp
  have sBb : sect (K := K) (Λ := Λ) 2 .Bb ≲ etaSize :=
    sect_of (fun F => F.represents F.I.length_Bb) l₂ h₂ hb
  have sBt : sect (K := K) (Λ := Λ) 2 .Btau ≲ etaSize :=
    sect_of (fun F => F.represents F.I.length_Btau) l₂ h₂ hB
  have sPt : sect (K := K) (Λ := Λ) 2 .dPtau ≲ etaSize :=
    sect_of (fun F => F.represents F.I.length_dPtau) l₂ h₂ hT
  have hB' : (fun F : SignedFace K Λ => F.face.normT F.B (F.face.ordinary F.B .Btau)) ≲
      etaSize := .le_of (fun F => (F.represents F.I.length_Btau).trace_eq.le) hB
  have sgt : sect (K := K) (Λ := Λ) 2 .gradtau ≲ etaSize := by
    have h : (fun F : SignedFace K Λ => sect 2 .dPtau F + sect 2 .Btau F +
        sect 4 .chi F * sect 4 .chi F + sect 2 .d F) ≲ etaSize :=
      ((sPt.add sBt).add (((first 0 (.inr rfl)).mul (first 0 (.inr rfl))).trans
        (.drop etaSize_le))).add (first 4 (.inl rfl))
    refine .trans ⟨(1+2*K).toNNReal,fun F => iSup₂_le fun t ht => ?_⟩ h
    refine (F.face.sectionPower_sum Finset.univ _ (fun j _ => ?_)
      (fun p hp => F.gradtau_le hp) l₂ ht).trans (mul_le_mul_right ?_ _)
    · fin_cases j
      · exact tame_dPtau F
      · exact tame_Btau F
      · exact (tc F).pow_const 2
      · exact td F
    · rw [Fin.sum_univ_four]
      refine add_le_add (add_le_add (add_le_add (le_sect 2 .dPtau F ht) (le_sect 2 .Btau F ht))
        ?_) (le_sect 2 .d F ht)
      refine (F.face.sectionPower_sq F.B _ t).trans_le ?_
      rw [sq]
      exact mul_le_mul' (le_sect 4 .chi F ht) (le_sect 4 .chi F ht)
  have derivatives (i : Fin 7) : sect (K := K) (Λ := Λ) 2 (derivativeList i) ≲ etaSize := by
    fin_cases i
    · exact sBb
    · exact sBt
    · exact sPt
    · have hq : (2:ℝ≥0∞) = 2 ∨ (2:ℝ≥0∞) = 4 := .inl rfl
      have tb : Tame K Λ .Bb := tame_Bb
      exact sect_list ![.zeta,.kappa,.d,.Bb] l₂ (by intro j; fin_cases j <;> assumption)
        (by intro j; fin_cases j; exacts [first 1 hq,first 2 hq,first 4 hq,sBb])
          fun F p hp => F.face.gradb_list hp F.charts
    · exact sgt
    · have hq : (2:ℝ≥0∞) = 2 ∨ (2:ℝ≥0∞) = 4 := .inl rfl
      exact sect_list ![.kP,.kappa,.nu,.d] l₂ (by intro j; fin_cases j <;> assumption)
        (by intro j; fin_cases j; exacts [first 6 hq,first 2 hq,first 5 hq,first 4 hq])
          fun F p hp => F.face.k_list hp
    · have hq : (2:ℝ≥0∞) = 2 ∨ (2:ℝ≥0∞) = 4 := .inl rfl
      exact sect_list ![.kappa,.kappaBar,.nu,.d] l₂ (by intro j; fin_cases j <;> assumption)
        (by intro j; fin_cases j; exacts [first 2 hq,first 3 hq,first 5 hq,first 4 hq])
          fun F p hp => F.face.acc_list hp
  have eχ := first_energy (fun F : SignedFace K Λ => F.represents (F.I.length_first 0))
    (fun F => F.represents F.I.length_nablaChi) (fun F => F.represents F.I.length_Lchi) hE₁
      ⟨first 0 (.inl rfl),first 0 (.inr rfl)⟩
  have eζ := first_energy (fun F : SignedFace K Λ => F.represents (F.I.length_first 1))
    (fun F => F.represents F.I.length_nablaZeta) (fun F => F.represents F.I.length_Lzeta) hE₂
      ⟨first 1 (.inl rfl),first 1 (.inr rfl)⟩
  have bH : bulk (K := K) (Λ := Λ) .BchiHat ≲ etaSize :=
    bulk_of (fun F => F.represents F.I.length_BchiHat) hH
  have bB : bulk (K := K) (Λ := Λ) .Btau ≲ etaSize :=
    .trans ⟨4,fun F => le_self_add.trans (F.face.norms_two F.charts (tame_Btau F)
      (F.represents F.I.length_Btau).ray_continuous).2⟩ hB'
  have bχ : bulk (K := K) (Λ := Λ) .Bchi ≲ etaSize :=
    bulk_list ![.BchiHat,.Btau] (by
      intro j; fin_cases j; exacts [tame_BchiHat,tame_Btau])
      (by intro j; fin_cases j; exacts [bH,bB]) fun F p hp => F.face.Bchi_list hp
  have bc : bulk (K := K) (Λ := Λ) .dc ≲ etaSize :=
    bulk_list ![.dPc,.Lc,.Bc] (by
      intro j; fin_cases j; exacts [tame_dPc,tame_Lc,tame_Bc])
      (by
        intro j; fin_cases j
        exacts [bulk_of (fun F => F.represents F.I.length_dPc) hc₁,
          bulk_of (fun F => F.represents F.I.length_Lc) hc₂,
            bulk_of (fun F => F.represents F.I.length_Bc) hc₃]) fun F p hp => F.face.dc_list hp
  have sτ : (fun F : SignedFace K Λ => ⨆ p ∈ F.face.sheet F.B, F.face.ordinary F.B .tau p) ≲
      etaSize := dominated_eta (A := 2*K) (by linarith) fun F => iSup₂_le fun p hp =>
    ENNReal.ofReal_le_ofReal (F.tau_sup hp)
  have sc : (fun F : SignedFace K Λ => ⨆ p ∈ F.face.sheet F.B, F.face.ordinary F.B .c p) ≲
      etaSize := by
    refine .trans ⟨2,fun F => iSup₂_le fun p hp => ?_⟩ sτ
    refine (F.face.c_list hp.1 F.charts).trans (mul_le_mul_right ?_ _)
    rw [Fin.sum_univ_one]
    exact le_iSup₂ (f := fun p (_ : p ∈ F.face.sheet F.B) => F.face.ordinary F.B .tau p) p hp
  have h₁ : (fun F : SignedFace K Λ => ∑ i, ⨆ t ∈ Icc 0 F.S,
      (F.face.sectionPower F.B 2 (F.face.ordinary F.B (fieldList i)) t +
        F.face.sectionPower F.B 4 (F.face.ordinary F.B (fieldList i)) t)) ≲ etaSize :=
    dominated_sum _ fun i _ => .le_of (fun F => iSup₂_le fun t ht =>
      add_le_add (le_sect 2 _ F ht) (le_sect 4 _ F ht))
        ((fields i (.inl rfl)).add (fields i (.inr rfl)))
  have h₃ : (fun F : SignedFace K Λ => ⨆ t ∈ Icc 0 F.S, ∑ i,
      F.face.sectionPower F.B 2 (F.face.ordinary F.B (derivativeList i)) t) ≲ etaSize :=
    .le_of (fun F => iSup₂_le fun t ht => Finset.sum_le_sum fun i _ => le_sect 2 _ F ht)
      (dominated_sum _ fun i _ => derivatives i)
  exact ((((h₁.add hB').add h₃).add (eχ.add eζ)).add ((bH.add bχ).add bc)).add (sτ.add sc)

/-- The constant of the estimate depends on K and Λ alone. -/
theorem exists_ordinary (K Λ : ℝ) : ∃ C : ℝ≥0, ∀ F : SignedFace K Λ,
    F.face.ordinarySum F.B ≤ C * etaSize F := by
  by_cases h : 1 ≤ K ∧ 1 ≤ Λ
  · exact ordinary_estimate h.1 h.2
  · exact ⟨0,fun F => (h ⟨F.broad.one_le,F.B.one_le_Λ⟩).elim⟩

end SignedFace

/-- **Lemma** `st:fd115-1:ordinary`. The constant depends on `K_b` and Λ alone, and the estimate
and the identities hold on every face of the prepared buffer. -/
theorem AngularPrefix.ordinary_derivatives : ∃ C : ℝ → ℝ → ℝ, (∀ K Λ, 0 ≤ C K Λ) ∧
    ∀ {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
      {p : Initial.Annulus.Parameters A} {P : AngularChoices p} {S h η : ℝ}
      (D : AngularPrefix P S h η) (f : Face),
        f.ordinarySum D.buffer.toBufferSlab ≤ ENNReal.ofReal (C P.Kb P.par.Λ * η) ∧
          f.Identities D.buffer.toBufferSlab := by
  choose C hC using SignedFace.exists_ordinary
  refine ⟨fun K Λ => C K Λ,fun K Λ => (C K Λ).2,fun {c A p P S h η} D f => ⟨?_,
    (D.signed f).identities⟩⟩
  refine (hC _ _ (D.signed f)).trans_eq ?_
  change _ = ENNReal.ofReal ((C P.Kb P.par.Λ : ℝ) * η)
  rw [ENNReal.ofReal_mul (C P.Kb P.par.Λ).coe_nonneg,ENNReal.ofReal_coe_nnreal]
  rfl

end Curvature.Optical.Buffer
