import Bible.Catalog
import Bible.Apocalypse

namespace Bible.ApocalypseDragon

/-! Rev.12.1 Rev.12.2 Rev.12.3 Rev.12.4 | woman-sun satan | Which numbers belong to the woman and which to the dragon?
The woman wears a crown of twelve stars. A second sign has seven heads, ten horns and seven diadems upon the heads. The fraction of stars drawn by the tail is described for the stars of heaven. Applying that fraction to the crown would require a separate identification. -/
theorem signs (stars : Talmud.Person → Nat)
    (heads horns crowns : Catalog.Entry → Nat)
    (first : stars Catalog.«woman-sun» = 12)
    (second : heads Catalog.satan = 7 ∧ horns Catalog.satan = 10 ∧ crowns Catalog.satan = 7) :
    stars Catalog.«woman-sun» > horns Catalog.satan ∧ crowns Catalog.satan = heads Catalog.satan ∧ horns Catalog.satan - heads Catalog.satan = 3 := by
  omega

/-! Rev.12.2 Rev.12.3 Rev.12.4 Rev.12.5 Rev.12.13 | woman-sun child-woman-sun satan | Who is pursued after the attempt against the child?
The dragon stands before the woman intending to devour her son. The child is taken to the throne. The subsequent persecution names the mother of that child. These facts distinguish the object of the first intention from the person later pursued. -/
theorem target (mother : Talmud.Person → Talmud.Person → Prop)
    (intends pursues : Catalog.Entry → Talmud.Person → Prop)
    (birth : mother Catalog.«woman-sun» Catalog.«child-woman-sun»)
    (aim : intends Catalog.satan Catalog.«child-woman-sun»)
    (chase : pursues Catalog.satan Catalog.«woman-sun») :
    ∃ x y, mother x y ∧ intends Catalog.satan y ∧ pursues Catalog.satan x ∧ x ≠ y := by
  exact ⟨Catalog.«woman-sun»,Catalog.«child-woman-sun»,birth,aim,chase,by decide⟩

/-! Rev.12.6 Rev.12.14 | woman-sun | Which value for one time would reconcile the two measures of nourishment?
One report gives 1,260 days. Interpret the later expression as one plus two plus half a time. If both measure the same period, twice the day count must equal seven equal units. On this interpretation only a unit of 360 days works. -/
theorem nourishment (days : Talmud.Person → Nat)
    (unit : Nat)
    (period : days Catalog.«woman-sun» = 1260) :
    2 * days Catalog.«woman-sun» = (2 + 4 + 1) * unit ↔ unit = 360 := by
  omega

/-! Rev.12.7 Rev.12.8 Rev.12.9 | michael satan | Who loses a place in heaven in the conflict with Michael?
Michael and his angels fight the dragon and its angels. The expulsion is reported for the latter side. The text expressly joins the dragon, serpent, devil and Satan. Replacing the name under which Michael's opponent appears therefore leaves the subject of expulsion fixed. -/
theorem michael (fights : Talmud.Person → Catalog.Entry → Prop)
    (dragon : Catalog.Entry)
    (castOut retained : Catalog.Entry → Prop)
    (battle : fights Catalog.michael dragon)
    (identification : dragon = Catalog.satan)
    (result : castOut dragon)
    (loss : ∀ x, castOut x → ¬ retained x) :
    fights Catalog.michael Catalog.satan ∧ ¬ retained Catalog.satan := by
  subst dragon
  exact ⟨battle,loss _ result⟩

/-! Rev.12.9 Rev.12.10 Rev.12.11 Rev.12.12 | satan jesus | How does the fall of the accuser lead to different announcements in heaven and at sea?
The proclamation names the power of Christ and the casting out of the accuser. Victory is described through the Lamb's blood and the testimony. The earlier argument about this descent gives both a reason to rejoice above and a warning for earth and sea. -/
theorem accuser (castOut : Catalog.Entry → Prop)
    (authority : Talmud.Person → Prop)
    (heaven earth sea : Prop)
    (fallen : castOut Catalog.satan)
    (voice : castOut Catalog.satan → authority Catalog.jesus ∧ heaven)
    (woe : castOut Catalog.satan → earth ∧ sea) :
    authority Catalog.jesus ∧ heaven ∧ earth ∧ sea := by
  exact ⟨(voice fallen).1, Apocalypse.shortTime _ _ _ _ (fun h => (voice h).2) woe fallen⟩

/-! Rev.12.13 Rev.12.14 Rev.12.15 Rev.12.16 | satan woman-sun | Why does the serpent's use of a river fail to determine the woman's fate?
The woman is given wings and pursued. The water is sent to carry her away, but the earth swallows it. If being swept away requires the attack to reach her and the swallowing prevents that, the intended consequence does not follow even though the water has been sent. -/
theorem waters (send : Catalog.Entry → Talmud.Person → Prop)
    (swallowed reached swept : Talmud.Person → Prop)
    (attack : send Catalog.satan Catalog.«woman-sun»)
    (earth : swallowed Catalog.«woman-sun»)
    (barrier : ∀ p, send Catalog.satan p → swallowed p → ¬ reached p)
    (needs : ∀ p, swept p → reached p) :
    send Catalog.satan Catalog.«woman-sun» ∧ ¬ swept Catalog.«woman-sun» := by
  exact ⟨attack,Apocalypse.river _ _ _ _ (barrier _) (needs _) attack earth⟩

/-! Rev.12.16 Rev.12.17 Rev.12.18 | woman-sun jesus | Who becomes the object of war after the earth helps the woman?
The next target is the rest of her offspring. The text describes them by keeping the commandments and having the testimony of Jesus. Any member of this target group therefore meets both descriptions. The line about the sand places the next vision by the sea. -/
theorem remnant (remnant witness : Nat → Talmud.Person → Prop)
    (keeps target : Nat → Prop)
    (war : ∀ p, target p → remnant p Catalog.«woman-sun»)
    (description : ∀ p, remnant p Catalog.«woman-sun» → keeps p ∧ witness p Catalog.jesus) :
    ∀ p, target p → keeps p ∧ witness p Catalog.jesus := by
  exact fun p t => description p (war p t)

end Bible.ApocalypseDragon
