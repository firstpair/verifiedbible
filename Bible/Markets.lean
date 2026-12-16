
namespace Bible.Markets

def entries : List (String × String × List String) := [
  ("Ezk.27.12", "Carthaginians", ["silver", "iron", "tin", "lead"]),
  ("Ezk.27.13", "Greece, Thubal and Mosoch", ["slaves", "brass"]),
  ("Ezk.27.14", "House of Thogorma", ["horses", "horsemen", "mules"]),
  ("Ezk.27.15", "Dedan", ["ivory", "ebony"]),
  ("Ezk.27.16", "Syria", ["precious stones", "purple", "broidered works", "fine linen", "silk", "chodchod"]),
  ("Ezk.27.17", "Juda and the land of Israel", ["corn", "balm", "honey", "oil", "rosin"]),
  ("Ezk.27.18", "Damascus", ["wine", "wool"]),
  ("Ezk.27.19", "Dan, Greece and Mosel", ["iron", "stacte", "calamus"]),
  ("Ezk.27.20", "Dedan", ["tapestry"]),
  ("Ezk.27.21", "Arabia and the princes of Cedar", ["lambs", "rams", "kids"]),
  ("Ezk.27.22", "Saba and Reema", ["spices", "precious stones", "gold"]),
  ("Ezk.27.23", "Haran, Chene, Eden, Saba, Assur and Chelmad", []),
  ("Ezk.27.24", "Merchants in the preceding list", ["blue cloth", "embroidered work", "precious riches", "cedars"]),
  ("Rev.18.12", "Merchants of the earth", ["gold", "silver", "precious stones", "pearls", "fine linen", "purple", "silk", "scarlet", "thyine wood", "ivory", "precious stone", "brass", "iron", "marble"]),
  ("Rev.18.13", "Merchants of the earth", ["cinnamon", "odours", "ointment", "frankincense", "wine", "oil", "fine flour", "wheat", "beasts", "sheep", "horses", "chariots", "slaves", "souls of men"])
]

def terms (book : String) : List String :=
  ((entries.filter fun row => row.1.startsWith book).flatMap fun row => row.2.2).eraseDups

def shared : List String :=
  (terms "Ezk.").filter fun item => (terms "Rev.").contains item

def mentions (item : String) : List String :=
  (entries.filter fun row => row.2.2.contains item).map Prod.fst

/-! Ezk.27.12 Ezk.27.13 Ezk.27.14 Ezk.27.15 Ezk.27.16 Ezk.27.17 Ezk.27.18 Ezk.27.19 Ezk.27.20 Ezk.27.21 Ezk.27.22 Ezk.27.23 Ezk.27.24 Rev.18.12 Rev.18.13 | tyre babylon ezekiel | How much vocabulary do the two trading lists share?
Count distinct selected English expressions for each book, with repeated mentions counted once. Keep exact wording, including singular and plural forms. The result measures overlap in this transcription of the lists. It makes no claim about prices or dependence of one author on the other. -/
theorem overlap : (terms "Ezk.").length = 36 ∧ (terms "Rev.").length = 28 ∧ shared.length = 13 := by
  decide +kernel

/-! Ezk.27.15 Ezk.27.20 | tyre dedan | Do the two entries for Dedan describe the same goods?
Collect the selected terms in verse order. Dedan occurs twice with distinct sets of goods, so a lookup retaining only the first entry loses the tapestry reference. -/
theorem dedan : ((entries.filter fun row => row.2.1 == "Dedan").map fun row => row.2.2) =
    [["ivory", "ebony"], ["tapestry"]] := by
  decide

/-! Ezk.27.12 Ezk.27.19 Rev.18.12 | tyre babylon greece | Why does the shared list count iron only once?
Iron occurs in two Tyrian entries and one later entry. One expression can have several source verses while contributing just once to the intersection. -/
theorem iron : mentions "iron" = ["Ezk.27.12", "Ezk.27.19", "Rev.18.12"] ∧ shared.count "iron" = 1 := by
  decide +kernel

/-! Ezk.27.13 Rev.18.13 | tyre babylon greece tubal meshech | Do both laments include the trade in enslaved people?
The Douay lists both include the word “slaves.” Revelation also ends the verse with “souls of men.” The check locates the wording, leaving the moral assessment to the reader. -/
theorem persons : mentions "slaves" = ["Ezk.27.13", "Rev.18.13"] ∧
    mentions "souls of men" = ["Rev.18.13"] := by
  decide

/-! Ezk.27.16 Ezk.27.22 Rev.18.12 Rev.18.16 | tyre babylon syria sheba | Does the city’s own finery repeat the merchants’ inventory?
The lament describes the city in fine linen, purple, scarlet, gold, precious stones and pearls. Filter that description against the common market terms. Scarlet and pearls occur on the Revelation side only. -/
theorem materials : (["fine linen", "purple", "scarlet", "gold", "precious stones", "pearls"].filter
    fun item => shared.contains item) = ["fine linen", "purple", "gold", "precious stones"] := by
  decide +kernel

/-! Ezk.27.17 Ezk.27.18 Ezk.27.21 Rev.18.13 | tyre damascus arabia babylon | Why do oil and wine count as matches while sheep and rams do not?
The comparison uses exact terms. Wine and oil occur in both selected lists. Grouping different words for livestock would require a separate classification. -/
theorem suppliers : "oil" ∈ shared ∧ "wine" ∈ shared ∧ "sheep" ∉ shared ∧ "rams" ∉ shared := by
  decide +kernel

end Bible.Markets
