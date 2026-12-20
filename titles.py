"""The 43 inherited title references beyond capitalized God and Lord.

These are reading aids. A corresponding Hebrew or Greek phrase does
not of itself identify the referent, and some translations differ.
"""

def witnesses():
    by_ref = {}

    def group(refs, words, note, lang='he'):
        for item in refs.split():
            en, _, other = item.partition('=')
            assert en not in by_ref
            by_ref[en] = dict(ref=other or en, lang=lang, words=words.split(), note=note)

    group('Jdg.6.15', 'אדני',
          'Gedeon says “my lord” in lower case. This form of address alone does not establish the speaker’s understanding of the visitor.')
    group('Rut.1.20 Job.21.15 Job.21.20 Job.22.23 Job.22.25 Job.29.5 Job.31.35 Job.32.8', 'שדי',
          'The English verse uses “the Almighty”.')
    group('Job.24.1', 'משדי', 'The title occurs in the phrase “from the Almighty”.')
    group('Job.34.10', 'ושדי', 'The English verse has “the Almighty” and prints “god” in lower case.')
    group('Job.37.23', 'שדי', 'The English verse begins “We cannot find him worthily”. Hebrew opens with the title.')
    group('Deu.32.8 Psa.9.3 Psa.76.11=Psa.77.11 Psa.77.17=Psa.78.17 Psa.81.6=Psa.82.6 Lam.3.35',
          'עליון', 'The English title is “most High”, with varying capitalization.')
    group('Lam.3.38 Psa.86.5=Psa.87.5', 'עליון', 'The English title is “the Highest”.')
    group('Psa.21.31=Psa.22.31', 'לאדני',
          'The Hebrew line continues after the words about serving him. The title is in that continuation.')
    group('Psa.67.15=Psa.68.15', 'שדי',
          'The English verse describes “he that is in heaven”. Hebrew has the title also used in Job.')
    group('Psa.104.45=Psa.105.45 Psa.112.9=Psa.113.9', 'הללו יה',
          'The Hebrew ending calls for praise. The English verse ends before this refrain.')
    group('Psa.145.1=Psa.146.1 Psa.147.9=Psa.147.20 Psa.148.14 Psa.149.9', 'הללו יה',
          'The English form “Alleluia” corresponds to the Hebrew call to praise.')
    group('Isa.14.14', 'לעליון', 'The speaker says “I will be like the most High”.')
    group('Dan.4.14 Dan.4.21 Dan.4.22 Dan.4.29 Dan.5.21 Dan.7.25', 'עליא',
          'The Aramaic text gives the title rendered “the most High”.')
    group('Dan.4.31', 'ולעליא', 'Nabuchodonosor blesses the most High.')
    group('Dan.7.22 Dan.7.27', 'עליונין', 'The title occurs in the phrase about the saints of the most High.')
    group('Hos.11.7', 'ואל על יקראהו',
          'STEP includes this passage. The Douay text speaks of a yoke. The Hebrew phrase is shown for comparison and its interpretation remains open.')
    group('Mrk.14.36 Rom.8.15', 'αββα ο πατηρ', 'The verse uses the address “Abba, Father”.', 'el')
    group('Luk.6.35', 'υψιστου', 'The phrase in English is “the sons of the Highest”.', 'el')
    group('Act.7.48', 'υψιστος', 'The English title is “the most High”.', 'el')
    return by_ref
